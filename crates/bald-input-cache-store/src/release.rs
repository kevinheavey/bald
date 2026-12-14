/// Settle a full link's output and note its identity while the build system
/// still waits on the link. Once released, the build may rewrite the output
/// in place (patchelf, strip): teardown must then record the output this
/// link wrote, which the next link will see has changed, not the rewrite.
/// Filesystems whose mtime moves at writeback settle in teardown, after the
/// sync they need; if `releasing` frees the build first, teardown holds the
/// output to the digest taken here (see `output_digest::confirm`).
pub fn settle_output_before_release(par: &bald_par::Par, cache: CacheCommit<'_>, releasing: bool) {
    if fast_relink_committed(cache.read()) {
        return;
    }
    let Some(out) = cache.output_path() else {
        return;
    };
    if mtime_moves_at_writeback_at(out) {
        if releasing && let Some(digests) = output_digests(cache.read()) {
            digests.release(take(par, out, build_id_at(cache), Some(digests)));
        }
    } else if touch_modified(out).is_ok()
        && let Some(stat) = bald_output_stat::stat_output(out)
        && stat.metadata.is_file()
    {
        let identity = sealed(par, cache, out, stat.cache_identity());
        record_settled_output(cache, identity);
    } else if releasing && let Some(digests) = output_digests(cache.read()) {
        // There is no identity for teardown to confirm. Once the build is
        // released, retrying could instead certify a replacement output.
        digests.release(None);
    }
}

/// The output identity to record: the one settled before release, or else
/// the output's identity after settling it now, which later callers reuse
/// rather than settle (and so move) the output again.
pub fn output_identity(par: &bald_par::Par, cache: CacheCommit<'_>, out: &Path) -> Option<CacheOutputIdentity> {
    settled_output(cache.read()).or_else(|| {
        if matches!(output_digests(cache.read()).and_then(|d| d.released()), Some(None)) {
            return None;
        }
        settle_output_best_effort(cache);
        let identity = bald_output_stat::stat_output(out)
            .filter(|stat| stat.metadata.is_file())
            .map(|stat| sealed(par, cache, out, stat.cache_identity()))?;
        record_settled_output(cache, identity);
        Some(identity)
    })
}
