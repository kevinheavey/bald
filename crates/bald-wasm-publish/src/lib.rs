//! Write a finished Wasm link's bytes to its output: atomically, through a
//! special file, to standard output, or through saved LTO temporaries.
use anyhow::Result;
use bald_input_cache_io::output_digest::OutputDigests;

pub fn publish(
    opts: &bald_wasm_options::Options,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    linked: bald_wasm_output::output::Linked,
    digests: Option<&OutputDigests>,
    check: impl FnOnce(&[(std::path::PathBuf, std::path::PathBuf)]) -> Result<()>,
) -> Result<()> {
    let bald_wasm_output::output::Linked { mut bytes, staged, .. } = linked;
    if opts.fatal_warnings && diagnostics.warnings() != 0 {
        return Err(bald_error::fatal_warnings().into());
    }
    if opts.lto_adapter.index_only.enabled() {
        return opts.saved_lto.as_ref().map_or(Ok(()), |saved| saved.publish(None, check));
    }
    if let Some(build_id) = &opts.build_id {
        build_id.append(&mut bytes)?;
    }
    if let Some(saved) = &opts.saved_lto {
        let full_image = staged.is_none();
        let mut tmp = if let Some(staged) = staged {
            staged.complete(&bytes)?
        } else {
            let mut tmp = bald_wasm_output::output::temporary_for(&opts.output)?;
            std::io::Write::write_all(&mut tmp, &bytes)?;
            tmp
        };
        std::io::Write::flush(&mut tmp)?;
        if opts.output.as_os_str() == "-" {
            saved.publish(None, check)?;
            return std::io::copy(&mut std::fs::File::open(tmp.path())?, &mut std::io::stdout().lock())
                .map(|_| ())
                .map_err(Into::into);
        }
        if bald_special_output::is_special(&opts.output) {
            saved.publish(None, check)?;
            return bald_special_output::copy_into(tmp.path(), &opts.output);
        }
        saved.publish(Some((tmp.path(), &opts.output)), check)?;
        if full_image && let Some(digests) = digests {
            bald_par::temp_root(|par| digests.note_written(par, &opts.output, &[&bytes]));
        }
        return Ok(());
    }
    if let Some(staged) = staged {
        debug_assert!(opts.build_id.is_none() && !opts.relocatable());
        return staged.finish(&bytes, &opts.output);
    }
    if opts.output.as_os_str() == "-" {
        use std::io::Write;
        return std::io::stdout().lock().write_all(&bytes).map_err(Into::into);
    }
    // Atomic publication also preserves an existing output on any earlier failure.
    let mut tmp = bald_wasm_output::output::temporary_for(&opts.output)?;
    std::io::Write::write_all(&mut tmp, &bytes)?;
    // `-o /dev/null` and friends are written through, never replaced.
    if bald_special_output::is_special(&opts.output) {
        std::io::Write::flush(&mut tmp)?;
        return bald_special_output::copy_into(tmp.path(), &opts.output);
    }
    // The bytes are the output: where the cache needs its digest, hash them.
    if let Some(digests) = digests {
        bald_par::temp_root(|par| digests.note_written(par, &opts.output, &[&bytes]));
    }
    bald_wasm_output::output::publish(tmp, &opts.output)
}
