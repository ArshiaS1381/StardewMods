using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using Microsoft.Xna.Framework.Graphics;
using StardewModdingAPI;
using StardewValley;

namespace ContentPatcher.Framework;

/// <summary>
/// Eliminates Disk I/O lag by keeping mod assets permanently in VRAM.
/// </summary>
internal class TextureCache : IDisposable
{
    private readonly IGameContentHelper ContentHelper;
    private readonly IMonitor Monitor;
    
    // ConcurrentDictionary allows safe access from parallel threads if we ever go back to that.
    // Maps "ContentPackID:RelativePath" -> Loaded Texture
    private readonly ConcurrentDictionary<string, Texture2D> Cache = new();
    
    // Track failed loads so we don't retry them (One-Strike Failure optimization)
    private readonly HashSet<string> FailedPaths = new();

    public TextureCache(IGameContentHelper contentHelper, IMonitor monitor)
    {
        this.ContentHelper = contentHelper;
        this.Monitor = monitor;
    }

    /// <summary>
    /// Preloads a specific file into VRAM.
    /// </summary>
    public void Preload(IContentPack pack, string relativePath)
    {
        string cacheKey = GetKey(pack, relativePath);
        if (this.Cache.ContainsKey(cacheKey) || this.FailedPaths.Contains(cacheKey))
            return;

        try
        {
            if (pack.HasFile(relativePath))
            {
                // Load into VRAM immediately
                Texture2D texture = pack.ModContent.Load<Texture2D>(relativePath);
                this.Cache[cacheKey] = texture;
            }
            else
            {
                this.FailedPaths.Add(cacheKey);
            }
        }
        catch (Exception ex)
        {
            this.Monitor.Log($"Failed to preload asset '{relativePath}' for {pack.Manifest.Name}: {ex.Message}", LogLevel.Warn);
            this.FailedPaths.Add(cacheKey);
        }
    }

    /// <summary>
    /// Gets a texture from the cache. Returns null if not found (caller must handle fallback).
    /// </summary>
    public Texture2D? Get(IContentPack pack, string relativePath)
    {
        string cacheKey = GetKey(pack, relativePath);
        
        if (this.Cache.TryGetValue(cacheKey, out Texture2D? texture))
        {
            // Check if texture was disposed by the game (rare but possible)
            if (!texture.IsDisposed)
                return texture;
                
            this.Cache.TryRemove(cacheKey, out _);
        }

        // If it wasn't preloaded, we don't load it here to avoid synchronous lag spikes.
        // We let the standard loader handle the "miss" (which will cause a stutter, but only once).
        return null;
    }

    private string GetKey(IContentPack pack, string path)
    {
        return $"{pack.Manifest.UniqueID}:{path}".ToLowerInvariant();
    }

    public void Dispose()
    {
        foreach (var texture in this.Cache.Values)
        {
            if (!texture.IsDisposed)
                texture.Dispose();
        }
        this.Cache.Clear();
    }
}