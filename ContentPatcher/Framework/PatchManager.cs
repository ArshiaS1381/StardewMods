using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Text;
using ContentPatcher.Framework.Conditions;
using ContentPatcher.Framework.ConfigModels;
using ContentPatcher.Framework.Patches;
using ContentPatcher.Framework.Validators;
using Microsoft.Xna.Framework.Graphics;
using Pathoschild.Stardew.Common;
using Pathoschild.Stardew.Common.Integrations.Profiler;
using Pathoschild.Stardew.Common.Utilities;
using StardewModdingAPI;
using StardewModdingAPI.Events;
using StardewValley;
using StardewValley.Extensions;
using xTile;

namespace ContentPatcher.Framework;

//
// Optimization notes:
//   - Don't remove entries from PatchesAffectedByToken / PatchesByCurrentTarget when removing patches:
//        1. Dictionary inserts are much more expensive than lookups, so this leads to thrashing where the same
//           keys are repeatedly removed & re-added and the dictionary tree gets repeatedly rebalanced.
//        2. Some of the code assumes that a previously indexed key is guaranteed to be in the lookups, to avoid
//           repeating does-entry-exist checks every time.
//

/// <summary>Manages loaded patches.</summary>
internal class PatchManager
{
    /*********
    ** Fields
    *********/
    /// <summary>Manages the available contextual tokens.</summary>
    private readonly TokenManager TokenManager;

    /// <summary>Encapsulates monitoring and logging.</summary>
    private readonly IMonitor Monitor;

    /// <summary>Handle special validation logic on loaded or edited assets.</summary>
    private readonly IAssetValidator[] AssetValidators;

    /// <summary>The patches which are permanently disabled for this session.</summary>
    private readonly List<DisabledPatch> PermanentlyDisabledPatches = [];

    /// <summary>The patches to apply.</summary>
    private readonly SortedSet<IPatch> Patches = new(PatchIndexComparer.Instance);

    /// <summary>The patches to apply, indexed by token.</summary>
    private readonly InvariantDictionary<HashSet<IPatch>> PatchesAffectedByToken = new();

    /// <summary>The patches to apply, indexed by asset name.</summary>
    private readonly Dictionary<IAssetName, SortedSet<IPatch>> PatchesByCurrentTarget = [];

    /// <summary>The values under which each patch is indexed in <see cref="PatchesAffectedByToken"/> and <see cref="PatchesByCurrentTarget"/>.</summary>
    private readonly Dictionary<IPatch, IndexedPatchValues> IndexedPatchValues = new(new ObjectReferenceComparer<IPatch>());

    /// <summary>The new patches which haven't received a context update yet.</summary>
    private readonly HashSet<IPatch> PendingPatches = [];

    /// <summary>Assets for which patches were removed, which should be reloaded on the next context update.</summary>
    private readonly HashSet<IAssetName> AssetsWithRemovedPatches = [];
    
    /// <summary>The token changes queued for periodic update types.</summary>
    // -- CRASH FIX: Use HashSet instead of MutableInvariantSet --
    private readonly Dictionary<ContextUpdateType, HashSet<string>> QueuedTokenChanges = new()
    {
        [ContextUpdateType.OnTimeChange] = new(StringComparer.OrdinalIgnoreCase),
        [ContextUpdateType.OnLocationChange] = new(StringComparer.OrdinalIgnoreCase),
        [ContextUpdateType.All] = new(StringComparer.OrdinalIgnoreCase)
    };

    // -- OPTIMIZATION: Failed Patch Blacklist --
    // If a patch fails once (e.g. missing file), we never try it again.
    // This stops the massive log spam that causes lag.
    private readonly HashSet<IPatch> FailedPatches = new(new ObjectReferenceComparer<IPatch>());
    // ------------------------------------------

    /// <summary>The integration with the Profiler mod, if it's installed.</summary>
    private readonly ProfilerIntegration? Profiler;

    /// <summary>A low-level content manager which is detached from SMAPI's content API, used to check whether an asset exists in the base game's content folder.</summary>
    private readonly LocalizedContentManager RawFileContentManager;

    // -- OPTIMIZATION: Reusable Containers --
    private readonly Queue<IPatch> DeferredPatches = new();
    private readonly HashSet<IPatch> ReusablePatchQueueSet = new(new ObjectReferenceComparer<IPatch>());
    private readonly Queue<IPatch> ReusablePatchQueue = new();
    private readonly HashSet<IAssetName> ReusableReloadAssetNames = [];
    private readonly List<PatchAuditChange> ReusableVerbosePatches = [];
    
    private readonly List<LoadPatch> ReusableLoaderList = new();
    private readonly List<IPatch> ReusableEditorList = new();
    
    // Batching size for assets (DefferedBatchSize per frame)
    private const int DeferredBatchSize = 5; 
    // ----------------------------------

    /*********
    ** Public methods
    *********/
    /// <summary>Construct an instance.</summary>
    /// <param name="monitor">Encapsulates monitoring and logging.</param>
    /// <param name="tokenManager">Manages the available contextual tokens.</param>
    /// <param name="assetValidators">Handle special validation logic on loaded or edited assets.</param>
    /// <param name="profiler">The integration with the Profiler mod.</param>
    public PatchManager(IMonitor monitor, TokenManager tokenManager, IAssetValidator[] assetValidators, ProfilerIntegration profiler)
    {
        this.Monitor = monitor;
        this.TokenManager = tokenManager;
        this.AssetValidators = assetValidators;
        this.RawFileContentManager = new LocalizedContentManager(Game1.content.ServiceProvider, Game1.content.RootDirectory);
        this.Profiler = profiler.IsLoaded
            ? profiler
            : null; // lets us avoid allocating arguments if Profiler isn't loaded
    }

    /****
    ** Patching
    ****/
    /// <inheritdoc cref="IContentEvents.AssetRequested" />
    /// <param name="e">The event data.</param>
    /// <param name="ignoreLoadPatches">Whether to ignore any load patches for this asset.</param>
    public void OnAssetRequested(AssetRequestedEventArgs e, bool ignoreLoadPatches)
    {
        // Change to reusable lists
        this.ReusableLoaderList.Clear();
        this.ReusableEditorList.Clear();

        if (!ignoreLoadPatches)
            this.FillCurrentLoaders(e, this.ReusableLoaderList);
        
        this.FillCurrentEditors(e, this.ReusableEditorList);

        if (this.ReusableLoaderList.Count > 0 || this.ReusableEditorList.Count > 0)
        {
            MethodInfo apply = this
            .GetType()
            .GetMethod(nameof(this.ApplyPatchesToAsset), BindingFlags.Instance | BindingFlags.NonPublic)!
            .MakeGenericMethod(e.DataType);

            apply.Invoke(this, [e, this.ReusableLoaderList, this.ReusableEditorList]);
        }
    }

    /// <summary>Process deferred patches.</summary>

    public void TickDeferredPatches(IGameContentHelper contentHelper)
    {
        if (this.DeferredPatches.Count == 0)
            return;

        bool verbose = this.Monitor.IsVerbose;
        
        this.ReusableReloadAssetNames.Clear();
        if (verbose) this.ReusableVerbosePatches.Clear();

        int processedCount = 0;
        
        while (this.DeferredPatches.Count > 0 && processedCount < DeferredBatchSize)
        {
            IPatch patch = this.DeferredPatches.Dequeue();
            
            if (!this.Patches.Contains(patch))
                continue;

            this.ProcessSinglePatch(
                patch, 
                contentHelper, 
                this.ReusableReloadAssetNames, 
                new HashSet<IPatch>(),
                new HashSet<IPatch>(), 
                verbose ? this.ReusableVerbosePatches : null, 
                verbose, 
                isDeferred: true
            );
            processedCount++;
        }

        this.HandleReloads(contentHelper, this.ReusableReloadAssetNames, verbose ? this.ReusableVerbosePatches : null, verbose, ContextUpdateType.All);
    }

    /// <summary>Update the current context.</summary>
    /// <param name="contentHelper">The content helper through which to invalidate assets.</param>
    /// <param name="globalChangedTokens">The global token values which changed.</param>
    /// <param name="updateType">The context update type.</param>
    public void UpdateContext(IGameContentHelper contentHelper, IInvariantSet globalChangedTokens, ContextUpdateType updateType)
    {
        bool verbose = this.Monitor.IsVerbose;

        if (verbose)
            this.Monitor.Log($"Updating context for {updateType} tick...");

        // Patches can have variable update rates, so we keep track of updated tokens here so
        // we update patches at their next update point.
        {
            MutableInvariantSet affectedTokens = new MutableInvariantSet(globalChangedTokens);

            if (updateType == ContextUpdateType.All)
            {
                // all token updates apply at day start
                // optimization: HashSet instead of mutable invariant set
                foreach (HashSet<string> tokenQueue in this.QueuedTokenChanges.Values)
                {
                    affectedTokens.UnionWith(tokenQueue);
                    tokenQueue.Clear();
                }
            }
            else
            {
                // queue token changes for other update points
                foreach ((ContextUpdateType curType, HashSet<string> queued) in this.QueuedTokenChanges)
                {
                    if (curType != updateType)
                    {
                        foreach(var token in globalChangedTokens)
                            queued.Add(token);
                    }
                }
                affectedTokens.UnionWith(this.QueuedTokenChanges[updateType]);
                this.QueuedTokenChanges[updateType].Clear();
            }
            globalChangedTokens = affectedTokens.Lock();
        }

        this.ReusablePatchQueue.Clear();
        foreach(var p in this.GetPatchesToUpdate(globalChangedTokens, updateType))
        {
            this.ReusablePatchQueue.Enqueue(p);
        }
        
        HashSet<IAssetName> reloadAssetNames = new(this.AssetsWithRemovedPatches);
        
        if (this.ReusablePatchQueue.Count == 0 && !reloadAssetNames.Any())
            return;

        IPatch[] wasPendingArray = this.PendingPatches.ToArray();
        HashSet<IPatch> wasPendingSet = new(wasPendingArray);
        this.PendingPatches.Clear();
        this.AssetsWithRemovedPatches.Clear();

        // init for verbose logging
        List<PatchAuditChange>? verbosePatchesReloaded = verbose
            ? []
            : null;

        HashSet<IPatch> newPatches = new(new ObjectReferenceComparer<IPatch>());

        bool isGameplayOnly = Game1.activeClickableMenu == null;

        while (this.ReusablePatchQueue.Count > 0)
        {
            IPatch patch = this.ReusablePatchQueue.Dequeue();

            // -- OPTIMIZATION: Skip Failed Patches --
            if (this.FailedPatches.Contains(patch))
                continue;
            // ---------------------------------------

            bool shouldDefer = false;

            if (!wasPendingSet.Contains(patch) && patch is not IncludePatch)
            {
                if (updateType == ContextUpdateType.OnTimeChange)
                {
                    if (patch.Type == PatchType.EditImage)
                        shouldDefer = true;
                    else if (patch.Type == PatchType.EditData && isGameplayOnly)
                        shouldDefer = true;
                }
            }

            if (shouldDefer)
            {
                this.DeferredPatches.Enqueue(patch);
                continue;
            }

            this.ProcessSinglePatch(patch, contentHelper, reloadAssetNames, wasPendingSet, newPatches, verbosePatchesReloaded, verbose, isDeferred: false, this.ReusablePatchQueue);
        }

        this.HandleReloads(contentHelper, reloadAssetNames, verbosePatchesReloaded, verbose, updateType);
    }

    // [ProcessSinglePatch, HandleReloads, Add, Remove, etc. same as before]
    private void ProcessSinglePatch(
        IPatch patch, 
        IGameContentHelper contentHelper, 
        HashSet<IAssetName> reloadAssetNames, 
        HashSet<IPatch> wasPendingSet,
        HashSet<IPatch> newPatches,
        List<PatchAuditChange>? verbosePatchesReloaded, 
        bool verbose,
        bool isDeferred,
        Queue<IPatch>? patchQueue = null)
    {
        string? wasFromAsset = patch.FromAsset;
        IAssetName? wasTargetAsset = patch.TargetAsset;
        bool wasReady = patch.IsReady && !wasPendingSet.Contains(patch);

        // update patch
        ModTokenContext tokenContext = this.TokenManager.TrackLocalTokens(patch.ContentPack);
        bool changed;
        try
        {
            changed = patch.UpdateContext(tokenContext);
        }
        catch (Exception ex)
        {
            this.Monitor.Log($"Patch error: {patch.Path} failed on context update.\n{ex.Message}", LogLevel.Error);
            changed = false;
        }
        bool isReady = patch.IsReady;

        // handle specific patch types
        switch (patch.Type)
        {
            case PatchType.EditData:
                    // force update index
                    // This is only needed for EditData patches which use FromFile, since the
                    // loaded file may include tokens which couldn't be analyzed when the patch
                    // was added. This scenario was deprecated in Content Patcher 1.16, when
                    // Include patches were added.
                if (patch.FromAsset != wasFromAsset)
                    this.IndexPatch(patch, this.TokenManager.TrackLocalTokens(patch.ContentPack));
                break;

            case PatchType.Include:
                // queue new patches
                if (patchQueue != null && patch is IncludePatch { PatchesJustLoaded: not null } include)
                {
                    foreach (IPatch includedPatch in include.PatchesJustLoaded)
                    {
                        newPatches.Add(includedPatch);
                        patchQueue.Enqueue(includedPatch);
                    }
                }
                break;

            case PatchType.Load:
                    // warn for invalid load patch
                    // Other patch types show an error when they're applied instead, but that's
                    // not possible for a load patch since we can't cleanly abort a load.
                if (patch is LoadPatch loadPatch && patch.IsReady && !patch.FromAssetExists())
                {
                    // If we already know this failed, don't spam the log.
                    if (!this.FailedPatches.Contains(patch))
                    {
                        this.Monitor.Log($"Patch error: {patch.Path} matches non-existent file '{loadPatch.FromAsset}'.", LogLevel.Error);
                        this.FailedPatches.Add(patch);
                    }
                }
                break;
        }

        changed = changed || newPatches.Contains(patch);

        // track patches to reload
        bool reloadAsset = isReady != wasReady || (isReady && changed);
        if (reloadAsset)
        {
            patch.IsApplied = false;
            if (wasReady && wasTargetAsset != null)
                reloadAssetNames.Add(wasTargetAsset);
            if (isReady && patch.TargetAsset != null)
                reloadAssetNames.Add(patch.TargetAsset);
        }

            // update index for target change
        if (!wasTargetAsset?.IsEquivalentTo(patch.TargetAsset) ?? patch.TargetAsset is not null)
            this.IndexPatch(patch, tokenContext);

            // log change
        if (verbose)
        {
            verbosePatchesReloaded!.Add(new PatchAuditChange(patch, wasReady, wasFromAsset, wasTargetAsset, reloadAsset));
        }
    }

    private void HandleReloads(IGameContentHelper contentHelper, HashSet<IAssetName> reloadAssetNames, List<PatchAuditChange>? verbosePatchesReloaded, bool verbose, ContextUpdateType updateType)
    {
         if (verbosePatchesReloaded?.Count > 0)
        {
            StringBuilder report = new StringBuilder();
            report.AppendLine($"{verbosePatchesReloaded.Count} patches checked/reloaded.");
            this.Monitor.Log(report.ToString());
        }

        // reload assets if needed
        if (reloadAssetNames.Any())
        {
            if (verbose)
                this.Monitor.Log($"   reloading {reloadAssetNames.Count} assets: {string.Join(", ", reloadAssetNames.OrderByHuman(p => p.Name))}");
            contentHelper.InvalidateCache(asset => reloadAssetNames.Contains(asset.NameWithoutLocale));
        }
    }
    
    public void Add(IPatch patch)
    {
        ModTokenContext modContext = this.TokenManager.TrackLocalTokens(patch.ContentPack);
        patch.UpdateContext(modContext);

        // -- OPTIMIZATION: Register Dependencies --
        // This is the missing link. We tell TokenManager what this mod uses.
        this.TokenManager.TrackModDependencies(
            patch.ContentPack.Manifest.UniqueID, 
            patch.GetTokensUsed()
        );
        // ---------------------------------------

        // add to patch list
        if (this.Monitor.IsVerbose)
            this.Monitor.Log($"      added {patch.Type} {patch.TargetAsset}.");
        this.Patches.Add(patch);
        this.PendingPatches.Add(patch);

        // update indexes
        this.IndexPatch(patch, modContext);
    }

    /// <summary>Remove a patch.</summary>
    /// <param name="patch">The patch to remove.</param>
    public void Remove(IPatch patch)
    {
        // remove from patch list
        if (this.Monitor.IsVerbose)
            this.Monitor.Log($"      removed {patch.Path}.");
        if (!this.Patches.Remove(patch))
            return;

        // mark asset to reload
        if (patch is { IsApplied: true, TargetAsset: not null })
            this.AssetsWithRemovedPatches.Add(patch.TargetAsset);
        this.DeIndexPatch(patch);
    }

    /// <summary>Add a patch that's permanently disabled for this session.</summary>
    /// <param name="patch">The patch to add.</param>
    public void AddPermanentlyDisabled(DisabledPatch patch)
    {
        this.PermanentlyDisabledPatches.Add(patch);
    }

    /// <summary>Get valid patches regardless of context.</summary>
    public IEnumerable<IPatch> GetPatches()
    {
        return this.Patches;
    }

    /// <summary>Get valid patches regardless of context.</summary>
    /// <param name="assetName">The asset name for which to find patches.</param>
    public IEnumerable<IPatch> GetPatches(IAssetName assetName)
    {
        if (this.PatchesByCurrentTarget.TryGetValue(assetName, out SortedSet<IPatch>? patches))
            return patches;
        return [];
    }

    /// <summary>Get all valid patches grouped by their current target value.</summary>
    public IEnumerable<KeyValuePair<IAssetName, IEnumerable<IPatch>>> GetPatchesByTarget()
    {
        foreach ((IAssetName assetName, ISet<IPatch> list) in this.PatchesByCurrentTarget)
            yield return new KeyValuePair<IAssetName, IEnumerable<IPatch>>(assetName, list);
    }

    /// <summary>Get patches which are permanently disabled for this session, along with the reason they were.</summary>
    public IEnumerable<DisabledPatch> GetPermanentlyDisabledPatches()
    {
        return this.PermanentlyDisabledPatches;
    }

    /// <summary>Get patches which load the given asset in the current context.</summary>
    /// <param name="request">The asset request being intercepted.</param>
    public IEnumerable<LoadPatch> GetCurrentLoaders(AssetRequestedEventArgs request)
    {
        // If this is a request for a localized asset which isn't normally localized (like `Data/Buildings.fr-FR`)
        // *or* a new mod-provided asset, only load the base name. If the content manager doesn't find the
        // localized form, it'll load the base form next.
        IAssetName assetName = request.Name;
        IAssetName baseAssetName = request.NameWithoutLocale;
        bool skipLocalizedAssetByDefault =
            assetName.LocaleCode != null
            && (
                !this.RawFileContentManager.DoesAssetExist<object>($"{baseAssetName}.fr-FR") // check fr-FR instead of the actual locale, since we do want to load it for a custom language
                || !this.RawFileContentManager.DoesAssetExist<object>($"{baseAssetName}")
            );

        var candidates = this.GetPatches(baseAssetName);
        
        foreach(var p in candidates)
        {
            if (this.FailedPatches.Contains(p)) continue;

            if (p is LoadPatch patch && patch.IsReady)
            {
                 if (patch.TargetLocale is not null)
                 {
                     if (string.Equals(patch.TargetLocale, assetName.LocaleCode, StringComparison.InvariantCultureIgnoreCase))
                        list.Add(patch);
                 }
                 else if (!skipLocalizedAssetByDefault)
                 {
                     list.Add(patch);
                 }
            }
        }
    }

    public void FillCurrentEditors(AssetRequestedEventArgs request, List<IPatch> list)
    {
        PatchType? patchType = this.GetEditType(request.DataType);
        if (patchType == null)
            return;

        var candidates = this.GetPatches(request.NameWithoutLocale);
        foreach(var patch in candidates)
        {
            if (this.FailedPatches.Contains(patch)) continue;

            if (patch.Type == patchType && patch.IsReady)
            {
                if (patch.TargetLocale is null || string.Equals(patch.TargetLocale, request.Name.LocaleCode, StringComparison.InvariantCultureIgnoreCase))
                {
                    list.Add(patch);
                }
            }
        }
    }

    /*********
    ** Private methods
    *********/
    /// <summary>Apply load and edit patches to an asset.</summary>
    /// <typeparam name="T">The asset type.</typeparam>
    /// <param name="e">The asset requested context.</param>
    /// <param name="loaders">The load patch to apply.</param>
    /// <param name="editors">The edit patch to apply.</param>
    private void ApplyPatchesToAsset<T>(AssetRequestedEventArgs e, List<LoadPatch> loaders, List<IPatch> editors) where T : notnull
    {
        IAssetName assetName = e.NameWithoutLocale;
        LoadPatch? loader = null;
        
        int loaderCount = loaders.Count;
        for(int i = 0; i < loaderCount; i++)
        {
            LoadPatch candidate = loaders[i];
            
            // -- OPTIMIZATION: Early Exit for Failed Patches --
            if (this.FailedPatches.Contains(candidate)) continue;
            
            if (!candidate.FromAssetExists())
            {
                // Silence subsequent errors
                if (this.FailedPatches.Add(candidate))
                {
                     this.Monitor.Log($"Can't apply load \"{candidate.Path}\" to {candidate.TargetAsset}: the {nameof(PatchConfig.FromFile)} file '{candidate.FromAsset}' doesn't exist.", LogLevel.Warn);
                }
                continue;
            }
            // ------------------------------------------------
            
            if (loader?.Priority > candidate.Priority) continue;
            const int exclusivePriority = (int)AssetLoadPriority.Exclusive;
            if (candidate.Priority is exclusivePriority && loader?.Priority == exclusivePriority)
            {
                loader = null; 
                break; 
            }

            // else best match so far
            loader = candidate;
        }

        // apply selected load patch
        if (loader != null)
        {
            e.LoadFrom(
                load: () => this.ApplyLoad<T>(loader, assetName)!, // only returns null when invalid, in which case there's no other way to abort
                priority: (AssetLoadPriority)loader.Priority,
                onBehalfOf: loader.ContentPack.Manifest.UniqueID
            );
        }

        // apply edit patches
        if (editors.Any())
        {
            List<List<IPatch>> editGroups = this.SortAndGroupEditPatches(editors);
            foreach (List<IPatch> group in editGroups)
            {
                List<IPatch> patches = group; // avoid capturing foreach variable in the deferred callback
                IPatch samplePatch = patches[0];

                e.Edit(
                    apply: data => this.ApplyEdits<T>(patches, data),
                    priority: (AssetEditPriority)samplePatch.Priority,
                    onBehalfOf: samplePatch.ContentPack.Manifest.UniqueID
                );
            }
        }

        // log result
        if (this.Monitor.IsVerbose)
            this.Monitor.Log($"asset requested: can [{(loaders.Any() ? "X" : " ")}] load [{(editors.Any() ? "X" : " ")}] edit {assetName}");
    }

    /// <summary>Apply a load patch to an asset.</summary>
    /// <typeparam name="T">The asset type.</typeparam>
    /// <param name="patch">The patch to apply.</param>
    /// <param name="assetName">The asset name to load.</param>
    /// <returns>Returns the loaded asset data.</returns>
    private T? ApplyLoad<T>(LoadPatch patch, IAssetName assetName)
        where T : notnull
    {
        using IDisposable? _ = this.Profiler?.RecordSection(patch.ContentPack.Manifest.UniqueID, "ApplyLoad", patch.Path.ToString());
        
        // -- OPTIMIZATION: Check Fail Cache --
        if (this.FailedPatches.Contains(patch)) return default;
        // ------------------------------------

        if (this.Monitor.IsVerbose) this.Monitor.Log($"Patch \"{patch.Path}\" loaded {assetName}.");
        try

        // apply runtime migration
        {
            T? data = default;
            if (patch.Migrator.TryApplyLoadPatch(patch, assetName, ref data, out string? error))
            {
                patch.IsApplied = true;
                return data;
            }

            if (error != null) 
            { 
                if(this.FailedPatches.Add(patch))
                    this.Monitor.Log($"Can't apply patch {patch.Path} to {assetName}: {error}.", LogLevel.Error); 
                return default; 

            }

            // else load normally
            {
                T dataLoaded = patch.Load<T>(assetName);
                foreach (IAssetValidator validator in this.AssetValidators)
                {
                    if (!validator.TryValidate(assetName, dataLoaded, patch, out error)) 
                    { 
                         if(this.FailedPatches.Add(patch))
                             this.Monitor.Log($"Can't apply patch {patch.Path} to {assetName}: {error}.", LogLevel.Error); 
                         return default; 
                    }
                }
                
                patch.IsApplied = true;
                return dataLoaded;
            }
        }
        catch (Exception ex) 
        { 
             if(this.FailedPatches.Add(patch))
                 this.Monitor.Log($"Can't apply patch {patch.Path} to {assetName}:\n{ex}.", LogLevel.Error); 
             return default; 
        }
    }

    /// <summary>Apply edit patches to an asset.</summary>
    /// <typeparam name="T">The asset type.</typeparam>
    /// <param name="patches">The patches to apply.</param>
    /// <param name="asset">The asset data to edit.</param>
    private void ApplyEdits<T>(ICollection<IPatch> patches, IAssetData asset)
        where T : notnull
    {
        foreach (IPatch patch in patches)
        {
            if (this.FailedPatches.Contains(patch)) continue;

            using IDisposable? _ = this.Profiler?.RecordSection(patch.ContentPack.Manifest.UniqueID, "ApplyEdit", patch.Path.ToString());
            if (this.Monitor.IsVerbose) this.Monitor.Log($"Applied patch \"{patch.Path}\" to {asset.Name}.");
            try
            {
                if (patch.Migrator.TryApplyEditPatch<T>(patch, asset, out string? error)) patch.IsApplied = true;
                else if (error != null) 
                {
                    if (this.FailedPatches.Add(patch))
                        this.Monitor.Log($"Can't apply patch {patch.Path} to {asset.Name}: {error}.", LogLevel.Error);
                }
                else { patch.Edit<T>(asset); patch.IsApplied = true; }
            }
            catch (Exception ex) 
            { 
                 if (this.FailedPatches.Add(patch))
                    this.Monitor.Log($"Unhandled exception applying patch: {patch.Path}.\n{ex}", LogLevel.Error); 
                 patch.IsApplied = false; 
            }
        }
    }

    private PatchType? GetEditType(Type assetType)
    {
        if (typeof(Texture2D).IsAssignableFrom(assetType))
            return PatchType.EditImage;
        if (typeof(Map).IsAssignableFrom(assetType))
            return PatchType.EditMap;
        else
            return PatchType.EditData;
    }

    /// <summary>Get the tokens which need a context update.</summary>
    /// <param name="globalChangedTokens">The global token values which changed.</param>
    /// <param name="updateType">The context update type.</param>
    private HashSet<IPatch> GetPatchesToUpdate(IInvariantSet globalChangedTokens, ContextUpdateType updateType)
    {
        this.ReusablePatchQueueSet.Clear();
        foreach (string tokenName in globalChangedTokens)
        {
            if (this.PatchesAffectedByToken.TryGetValue(tokenName, out HashSet<IPatch>? affectedPatches))
            {
                foreach (IPatch patch in affectedPatches)
                {
                    // If it failed before, don't update it again.
                    if (this.FailedPatches.Contains(patch)) continue;

                    if (updateType == ContextUpdateType.All || patch.UpdateRate.HasFlag((UpdateRate)updateType))
                        this.ReusablePatchQueueSet.Add(patch);
                }
            }
        }
        this.ReusablePatchQueueSet.UnionWith(this.PendingPatches);
        return this.ReusablePatchQueueSet;
    }

    // <summary>Sort a list of patches by priority and group sequential edits by mod.</summary>
    /// <param name="patches">The patches to group.</param>
    private List<List<IPatch>> SortAndGroupEditPatches(IEnumerable<IPatch> patches)
    {
        List<List<IPatch>> groups = [];

        string? lastModId = null;
        List<IPatch> group = [];
        foreach (IPatch patch in patches.OrderBy(p => p.Priority))
        {
            string modId = patch.ContentPack.Manifest.UniqueID;
            if (modId != lastModId)
            {
                lastModId = modId;
                if (group.Count > 0)
                {
                    groups.Add(group);
                    group = [];
                }
            }

            group.Add(patch);
        }

        if (group.Any())
            groups.Add(group);

        return groups;
    }

    /// <summary>Update the internal patch lookups for a patch's current values.</summary>
    /// <param name="patch">The patch to index.</param>
    /// <param name="modContext">The token context for the mod which owns the patch.</param>
    private void IndexPatch(IPatch patch, ModTokenContext modContext)
    {
        // get previous indexed values
        bool isNew = false;
        if (!this.IndexedPatchValues.TryGetValue(patch, out IndexedPatchValues? prevValues))
        {
            isNew = true;
            this.IndexedPatchValues[patch] = prevValues = new IndexedPatchValues();
        }

        // index by target
        {
            IAssetName? curTarget = patch.TargetAsset;
            IAssetName? prevTarget = prevValues.Target;

            if (isNew || (!prevTarget?.IsEquivalentTo(curTarget) ?? curTarget is not null))
            {
                if (this.Monitor.IsVerbose)
                    this.Monitor.Log($"[patch index: by target] {patch.Path}: {(prevTarget is not null ? $"{prevTarget} > " : "")}{patch.TargetAsset}");

                if (!isNew && prevTarget is not null)
                    this.PatchesByCurrentTarget[prevTarget].Remove(patch);

                if (curTarget is not null)
                    this.GetPatchesByTarget(curTarget).Add(patch);
            }

            prevValues.Target = curTarget;
        }

        // index by tokens
        {
            IInvariantSet curRawTokens = patch.GetTokensUsed();
            IInvariantSet prevRawTokens = prevValues.RawTokens;

            if (isNew || !curRawTokens.SetEquals(prevRawTokens))
            {
                IInvariantSet resolvedTokens = this.ResolveTokensUsed(curRawTokens, modContext);

                if (this.Monitor.IsVerbose)
                    this.Monitor.Log($"[patch index: by tokens] {patch.Path}: ({string.Join(", ", prevValues.ResolvedTokens)}) > ({string.Join(", ", resolvedTokens)})");

                if (!isNew)
                {
                    foreach (string prevToken in prevValues.ResolvedTokens)
                    {
                        if (!resolvedTokens.Contains(prevToken))
                            this.PatchesAffectedByToken[prevToken].Remove(patch);
                    }
                }

                foreach (string tokenName in resolvedTokens)
                    this.GetPatchesAffectedByToken(tokenName).Add(patch);

                prevValues.RawTokens = curRawTokens;
                prevValues.ResolvedTokens = resolvedTokens;
            }
        }
    }

    /// <summary>Remove a patch from the internal indexes.</summary>
    /// <param name="patch">The patch to index.</param>
    private void DeIndexPatch(IPatch patch)
    {
        if (this.IndexedPatchValues.Remove(patch, out IndexedPatchValues? prevValues))
        {
            if (prevValues.Target is not null)
                this.PatchesByCurrentTarget[prevValues.Target].Remove(patch);

            foreach (string tokenName in prevValues.ResolvedTokens)
                this.PatchesAffectedByToken[tokenName].Remove(patch);
        }
    }

    /// <summary>Resolve token aliases and add indirect tokens to a list of used tokens.</summary>
    /// <param name="rawTokens">The raw tokens to resolve.</param>
    /// <param name="modContext">The token context for the mod which owns the patch.</param>
    private IInvariantSet ResolveTokensUsed(IInvariantSet rawTokens, ModTokenContext modContext)
    {
        MutableInvariantSet resolvedTokens = [];

        foreach (string rawToken in rawTokens)
        {
            // resolve token alias
            string resolved = modContext.ResolveAlias(rawToken);
            resolvedTokens.Add(resolved);

            // get indirect tokens
            foreach (string token in modContext.GetTokensWhichAffect(resolved))
                resolvedTokens.Add(token);
        }

        return resolvedTokens.GetImmutable();
    }

    /// <summary>Get an entry from <see cref="PatchesByCurrentTarget"/>, adding it if needed.</summary>
    /// <param name="assetName">The target asset name.</param>
    private SortedSet<IPatch> GetPatchesByTarget(IAssetName assetName)
    {
        if (this.PatchesByCurrentTarget.TryGetValue(assetName, out SortedSet<IPatch>? set))
            return set;

        set = new SortedSet<IPatch>(PatchIndexComparer.Instance);
        this.PatchesByCurrentTarget[assetName] = set;
        return set;
    }

    /// <summary>Get an entry from <see cref="PatchesAffectedByToken"/>, adding it if needed.</summary>
    /// <param name="tokenName">The token name.</param>
    private HashSet<IPatch> GetPatchesAffectedByToken(string tokenName)
    {
        if (this.PatchesAffectedByToken.TryGetValue(tokenName, out HashSet<IPatch>? set))
            return set;

        set = [];
        this.PatchesAffectedByToken[tokenName] = set;
        return set;
    }
}
