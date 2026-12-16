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
        let Some(source) = OutputSource::for_path(cache, out) else { return };
        let identity = sealed(par, cache, source, stat.cache_identity());
        record_settled_output(cache, identity);
    } else if releasing && let Some(digests) = output_digests(cache.read()) {
        // There is no identity for teardown to confirm. Once the build is
        // released, retrying could instead certify a replacement output.
        digests.release(None);
    }
}

/// A path alone can establish an identity only before release. Delayed
/// writeback must confirm the bytes held at release. Failed capture grants
/// neither operation, so teardown cannot stat a replacement.
enum OutputSource<'a> {
    Foreground(&'a Path),
    Released(&'a Path, &'a OutputDigest),
}

impl<'a> OutputSource<'a> {
    fn for_path<'link: 'a>(cache: CacheCommit<'link>, out: &'a Path) -> Option<Self> {
        Some(match output_digests(cache.read()).and_then(|d| d.released_ref()) {
            None => Self::Foreground(out),
            Some(digest) => Self::Released(out, digest?),
        })
    }
}

/// A raw stat is insufficient to stamp a refreshed generation.
#[derive(Clone, Copy)]
struct Captured(CacheOutputIdentity);
impl Captured {
    fn get(par: &bald_par::Par, cache: CacheCommit<'_>, out: &Path) -> Option<Self> {
        if let Some(identity) = settled_output(cache.read()) {
            return Some(Self(identity));
        }
        let source = OutputSource::for_path(cache, out)?;
        settle_output_best_effort(cache);
        let stat = bald_output_stat::stat_output(out).filter(|stat| stat.metadata.is_file())?;
        let identity = sealed(par, cache, source, stat.cache_identity());
        record_settled_output(cache, identity);
        Some(Self(identity))
    }
}

/// Reuse the first settled identity without moving the output's mtime again.
pub fn output_identity(par: &bald_par::Par, cache: CacheCommit<'_>, out: &Path) -> Option<CacheOutputIdentity> {
    Captured::get(par, cache, out).map(|captured| captured.0)
}
