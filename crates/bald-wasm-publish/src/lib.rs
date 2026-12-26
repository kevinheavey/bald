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
    let (mut image, workers) = (linked.image, linked.workers);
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
                std::io::Write::write_all(&mut tmp.file, &bytes)?;
                (tmp, Some(bytes))
            }
        };
        std::io::Write::flush(&mut tmp.file)?;
        if opts.module.output.as_os_str() == "-" {
            saved.publish(None, check)?;
            return std::io::copy(&mut std::fs::File::open(tmp.file.path())?, &mut std::io::stdout().lock())
                .map(|_| ())
                .map_err(Into::into);
        }
        if bald_special_output::is_special(&opts.module.output) {
            saved.publish(None, check)?;
            return bald_special_output::copy_into(tmp.file.path(), &opts.module.output);
        }
        if let Some(digests) = digests {
            if let Some(bytes) = &full {
                digests.note_written(par, &opts.module.output, &[bytes]);
            }
            digests.settle_written(tmp.file.path().to_owned().into());
        }
        return saved.publish(Some((tmp.file.path(), &opts.module.output)), check);
    }
    // Atomic publication also preserves an existing output on any earlier failure.
    let (mut tmp, full) = match image {
        Image::Staged { prefix, remaining } => (prefix.complete(&remaining)?, None),
        Image::Full(bytes) => {
            if opts.module.output.as_os_str() == "-" {
                return std::io::Write::write_all(&mut std::io::stdout().lock(), &bytes).map_err(Into::into);
            }
            let mut tmp = bald_wasm_output::output::temporary_for(&opts.module.output)?;
            write_module(par, workers.as_deref(), &mut tmp.file, &bytes)?;
            (tmp, Some(bytes))
        }
    };
    // `-o /dev/null` and friends are written through, never replaced.
    if bald_special_output::is_special(&opts.module.output) {
        std::io::Write::flush(&mut tmp.file)?;
        return bald_special_output::copy_into(tmp.file.path(), &opts.module.output);
    }
    // The bytes are the output: where the cache needs its digest, hash them.
    if let Some(digests) = digests {
        if let Some(bytes) = &full {
            digests.note_written(par, &opts.module.output, &[bytes]);
        }
        digests.settle_written(tmp.file.path().to_owned().into());
    }
    bald_wasm_output::output::publish(tmp, &opts.module.output)
}

/// Write a module's bytes to its temporary file, a large one with `workers`.
fn write_module(
    par: &bald_par::Par,
    workers: Option<&rayon::ThreadPool>,
    tmp: &mut tempfile::NamedTempFile,
    bytes: &[u8],
) -> std::io::Result<()> {
    if let Some(workers) = workers {
        let mapped = par.install_in(workers, |par| -> std::io::Result<bool> {
            let Some(mut map) = bald_output_mapped::map(tmp.as_file(), tmp.path(), bytes.len())? else {
                return Ok(false);
            };
            bald_output_mapped::copy(par, &mut map, bytes);
            // Unmapping takes milliseconds that the link need not wait for.
            par.spawn(|_| drop(map));
            Ok(true)
        })?;
        if mapped {
            return Ok(());
        }
    }
    std::io::Write::write_all(tmp, bytes)
}
