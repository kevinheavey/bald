//! The file that a signed patch is written to, on every host: `bald-macho-incr` patches without the rest of this crate.

/// Stage a signed patch of `output`, taking away the name that the spare
/// beside `cache` gives the file: with two it would not be written in place.
pub fn stage(
    output: &std::path::Path,
    file: &std::fs::File,
    (transaction, prepared): (&bald_output_io::OutputTransaction, Option<bald_output_clone::Pending>),
    cache: Option<&std::path::Path>,
) -> anyhow::Result<Option<std::fs::File>> {
    #[cfg(target_os = "linux")]
    if let Some(cache) = cache {
        bald_output_spare::release(output, cache);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = cache;
    bald_output_io::stage_prepared_signed_patch(output, file, transaction, prepared)
}
