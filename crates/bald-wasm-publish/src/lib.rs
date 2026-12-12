//! Write a finished Wasm link's bytes to its output: atomically, through a
//! special file, to standard output, or through saved LTO temporaries.
use anyhow::Result;
use bald_input_cache_io::output_digest::OutputDigests;

pub fn publish(
    par: &bald_par::Par,
    opts: &bald_wasm_options::Options,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    linked: bald_wasm_output::output::Linked,
    digests: Option<&OutputDigests>,
    check: impl FnOnce(&[(std::path::PathBuf, std::path::PathBuf)]) -> Result<()>,
) -> Result<()> {
    use bald_wasm_output::output::Image;
    let mut image = linked.image;
    if opts.diagnostics.fatal_warnings && diagnostics.warnings() != 0 {
        return Err(bald_error::fatal_warnings().into());
    }
    if opts.lto_adapter.index_only.enabled() {
        return opts.saved_lto.as_ref().map_or(Ok(()), |saved| saved.publish(None, check));
    }
    if let Some(build_id) = &opts.build_id {
        let Image::Full(bytes) = &mut image else { anyhow::bail!("build ID requires a complete Wasm image") };
        build_id.append(bytes)?;
    }
    if let Some(saved) = &opts.saved_lto {
        let (mut tmp, full) = match image {
            Image::Staged { prefix, remaining } => (prefix.complete(&remaining)?, None),
            Image::Full(bytes) => {
                let mut tmp = bald_wasm_output::output::temporary_for(&opts.module.output)?;
                std::io::Write::write_all(&mut tmp, &bytes)?;
                (tmp, Some(bytes))
            }
        };
        std::io::Write::flush(&mut tmp)?;
        if opts.module.output.as_os_str() == "-" {
            saved.publish(None, check)?;
            return std::io::copy(&mut std::fs::File::open(tmp.path())?, &mut std::io::stdout().lock())
                .map(|_| ())
                .map_err(Into::into);
        }
        if bald_special_output::is_special(&opts.module.output) {
            saved.publish(None, check)?;
            return bald_special_output::copy_into(tmp.path(), &opts.module.output);
        }
        saved.publish(Some((tmp.path(), &opts.module.output)), check)?;
        if let (Some(bytes), Some(digests)) = (full, digests) {
            digests.note_written(par, &opts.module.output, &[&bytes]);
        }
        return Ok(());
    }
    let bytes = match image {
        Image::Full(bytes) => bytes,
        Image::Staged { prefix, remaining } => {
            debug_assert!(!opts.relocatable());
            return prefix.finish(&remaining, &opts.module.output);
        }
    };
    if opts.module.output.as_os_str() == "-" {
        use std::io::Write;
        return std::io::stdout().lock().write_all(&bytes).map_err(Into::into);
    }
    // Atomic publication also preserves an existing output on any earlier failure.
    let mut tmp = bald_wasm_output::output::temporary_for(&opts.module.output)?;
    std::io::Write::write_all(&mut tmp, &bytes)?;
    // `-o /dev/null` and friends are written through, never replaced.
    if bald_special_output::is_special(&opts.module.output) {
        std::io::Write::flush(&mut tmp)?;
        return bald_special_output::copy_into(tmp.path(), &opts.module.output);
    }
    // The bytes are the output: where the cache needs its digest, hash them.
    if let Some(digests) = digests {
        digests.note_written(par, &opts.module.output, &[&bytes]);
    }
    bald_wasm_output::output::publish(tmp, &opts.module.output)
}
