//! The file that a signed patch is written to, on every host: `bald-macho-incr` patches without the rest of this crate.

/// Stage a signed patch of `output`, taking away the name that the spare
/// beside `cache` gives the file: with two it would not be written in place.
pub fn stage(
    output: &std::path::Path,
    file: &std::fs::File,
    (transaction, prepared): (&bald_output_io::OutputTransaction, Option<bald_output_clone::Pending>),
    cache: bald_input_cache_state::CacheCommit<'_>,
) -> anyhow::Result<Option<std::fs::File>> {
    #[cfg(target_os = "linux")]
    if let Some(cache) = cache.cache_path() {
        bald_output_spare::release(output, cache);
    }
    // There the copy kept beside the cache is a hard link of the output, and
    // so is cargo's uplift of one that rustc deleted and the copy restored.
    #[cfg(windows)]
    {
        let mut names: Vec<_> = cache.cache_path().map(bald_output_retain::path_beside).into_iter().collect();
        if bald_output_retain::restored(cache.read(), output) {
            names.extend(bald_default_cache::cargo_uplift(output));
        }
        let names: Vec<_> = names.iter().map(std::path::PathBuf::as_path).collect();
        let mode = bald_output_io::OutputMode::Executable;
        bald_output_io::stage_for_patch_among(output, file, transaction, mode, &names)?;
        let _ = prepared;
        Ok(None)
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    let _ = cache;
    #[cfg(not(windows))]
    bald_output_io::stage_prepared_signed_patch(output, file, transaction, prepared)
}
