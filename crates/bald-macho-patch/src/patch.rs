use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_state::CacheCommit;
use bald_input_load::InputContext;
use bald_macho_patch_snapshot::path_beside;
use bald_output_io::OutputTransaction;
#[cfg(target_os = "macos")]
use std::os::unix::fs::FileExt as _;
use std::path::Path;

pub struct PatchRequest<'a, 'link, 'cache> {
    pub context: &'a InputContext<'link>,
    pub cache: CacheCommit<'cache>,
    pub output: &'a Path,
    pub transaction: &'a OutputTransaction,
    /// Whether the link also writes a map, replayed from the last link's.
    pub map: bool,
}

/// Patch the output for `changes` and commit the cache, or say why the
/// link must run in full. Nothing is written unless every change is proven.
pub fn patch(par: &bald_par::Par, request: &PatchRequest<'_, '_, '_>, changes: &ForeignChanges) -> Result<(), String> {
    if changes.churn.is_some() {
        return Err("codegen units came and went, which only an incremental image's patch follows".into());
    }
    let cache_path = request.cache.cache_path().ok_or("no relink cache")?;
    #[cfg(target_os = "macos")]
    let early = |par: &bald_par::Par, file: &std::fs::File, writes: &[(usize, &[u8])]| {
        prepare_dense(par, request, file, writes)
    };
    #[cfg(target_os = "macos")]
    let writer = Some(&early as &bald_macho_patch_pages::EarlyBody<'_, _>);
    #[cfg(not(target_os = "macos"))]
    let writer = None;
    let plan = bald_macho_patch_proof::prove(par, request.context, cache_path, request.output, changes, writer)?;
    commit(par, request, changes, plan)
}

#[cfg(target_os = "macos")]
fn prepare_dense(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    source: &std::fs::File,
    writes: &[(usize, &[u8])],
) -> Option<bald_output_clone::Ready> {
    // Coarse clocks retain the established output-digest proof and writer.
    if bald_input_cache_io::output_digest::needed(source) {
        return None;
    }
    let pending = bald_output_io::prepare_signed_patch(par, request.output, None, request.transaction).ok()??;
    let ready = pending.finish().ok()??;
    let ranges: Vec<_> = writes.iter().map(|&(at, bytes)| (at as u64, bytes)).collect();
    bald_output_clone::rewrite(ready.file(), source, &ranges, source.metadata().ok()?.len()).ok()?;
    Some(ready)
}

#[cfg(target_os = "macos")]
type Artifact = bald_output_clone::Ready;
#[cfg(not(target_os = "macos"))]
type Artifact = std::convert::Infallible;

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

pub(crate) fn commit(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
    plan: bald_macho_patch_proof::Plan<'_, Artifact>,
) -> Result<(), String> {
    if request.map && (plan.patch().literals || !plan.patch().renamed.1.is_empty()) {
        return Err("the link map names an archive member or a literal that changed".into());
    }
    let snapshot_path = path_beside(request.cache.cache_path().ok_or("no relink cache")?);
    #[cfg(not(target_os = "macos"))]
    let (patch, adopted) = plan.adopt::<String>(|never| match never {})?;
    #[cfg(target_os = "macos")]
    let (patch, adopted) = plan
        .adopt(|artifact| bald_output_io::adopt_prepared_artifact(request.output, artifact, request.transaction))
        .map_err(|error| format!("the output cannot be staged: {error}"))?;
    let bald_macho_patch_proof::Patch { source: file, mut snapshot, writes, uuid, code_limit, zeros, .. } = patch;
    let dense = cfg!(target_os = "macos")
        && code_limit >= 64 << 10
        && writes.iter().map(|(_, bytes)| bytes.len()).sum::<usize>() > code_limit / 4;
    let (replacement, remaining) = match adopted {
        Some(body) => (Some(body.file), Some(body.remaining)),
        None => {
            let replacement = if dense {
                bald_output_io::fresh_signed_patch(request.output, request.transaction).map(Some)
            } else {
                stage(request.output, &file, (request.transaction, None), request.cache.cache_path())
            }
            .map_err(|error| format!("the output cannot be staged: {error}"))?;
            (replacement, None)
        }
    };
    #[cfg(not(target_os = "macos"))]
    let _ = (zeros, remaining);
    // Staged: no other link reaches it by name now. (macOS patches a copy.)
    #[cfg(not(target_os = "macos"))]
    if !bald_input_cache_state::holds_loaded_output(request.context.cache_read(), &file) {
        return Err("the output changed since the relink proof".into());
    }
    let source = &file;
    let file = replacement.as_ref().unwrap_or(source);
    #[cfg(target_os = "macos")]
    {
        let ranges: Vec<_> = writes
            .iter()
            .filter(|(at, bytes)| {
                remaining.is_none_or(|(start, end)| *at >= code_limit || (*at < end && at + bytes.len() > start))
            })
            .map(|(at, bytes)| (*at as u64, bytes.as_ref()))
            .collect();
        let len = file.metadata().map_err(|error| error.to_string())?.len();
        let written = if remaining.is_some() {
            ranges.iter().try_for_each(|&(at, bytes)| file.write_all_at(bytes, at))
        } else if dense {
            bald_output_clone::rewrite_with_zeros(
                file,
                source,
                &ranges,
                source.metadata().map_err(|e| e.to_string())?.len(),
                &zeros,
            )
        } else {
            bald_output_clone::write(file, source, &ranges, len)
        };
        written.map_err(|error| format!("cannot write the signed patch: {error}"))?;
    }
    #[cfg(not(target_os = "macos"))]
    bald_output_patch_write::write_ranges(file, writes.iter().map(|(at, bytes)| (*at as u64, bytes.as_ref())), None)
        .map_err(|_| String::from("the output cannot be written"))?;
    // Borrowed pages were signed before the output writer read them again.
    // Do not publish if their input identity moved during that interval.
    if writes.iter().any(|(_, bytes)| matches!(bytes, std::borrow::Cow::Borrowed(_)))
        && !borrowed_inputs_unchanged(request.context, changes)
    {
        return Err("a borrowed patch input changed before publication".into());
    }
    bald_input_cache_store::settle_written(request.cache, request.transaction.resolve(request.output));
    request.transaction.publish(par).map_err(|error| format!("the output cannot be published: {error}"))?;
    let dirty: Vec<_> = (writes.iter()).map(|(at, bytes)| *at..at + bytes.len()).collect();
    bald_fast_relink_commit::commit_foreign(par, request.cache, changes, &dirty);
    snapshot.uuid = uuid;
    let output = request.output.to_owned();
    // A copy kept for rustc's deletion of the output must follow the patch,
    // or the next link restores the output as it was before it.
    let kept =
        request.cache.cache_path().map(Path::to_owned).filter(|cache| bald_output_retain::path_beside(cache).exists());
    request.context.defer(move |par, _| {
        // APFS pushes a written file's dirty pages as it closes: close the
        // published file after the link.
        drop(replacement);
        bald_output_clone::warm(&output);
        if snapshot.save(&snapshot_path).is_none() {
            let _ = std::fs::remove_file(&snapshot_path);
        }
        if let Some(cache) = kept {
            bald_output_retain::retain(par, &output, &cache);
        }
    });
    Ok(())
}

/// Guard inputs read again after signing borrowed pages.
pub fn borrowed_inputs_unchanged(context: &bald_input_load::InputContext<'_>, changes: &ForeignChanges) -> bool {
    changes
        .files
        .iter()
        .all(|input| input_unchanged(&context.resolve(Path::new(&input.path)), input.data.len(), input.read_time))
}

fn input_unchanged(path: &Path, size: usize, time: Option<bald_input_name::NoteTime>) -> bool {
    std::fs::metadata(path)
        .is_ok_and(|md| md.len() == size as u64 && time == Some(bald_input_generation_note::path_note(path, &md)))
}

#[cfg(test)]
mod tests {
    use super::input_unchanged;
    use std::io::Write as _;

    #[test]
    fn borrowed_input_publication_requires_the_inspected_identity() {
        let mut input = tempfile::NamedTempFile::new().unwrap();
        input.write_all(&[1; 37]).unwrap();
        let metadata = input.as_file().metadata().unwrap();
        let observed = Some(bald_input_generation_note::file_note(input.as_file(), &metadata));
        assert!(input_unchanged(input.path(), 37, observed));
        assert!(!input_unchanged(input.path(), 37, None));
        assert!(!input_unchanged(input.path(), 36, observed));
        let later = metadata.modified().unwrap() + std::time::Duration::from_secs(1);
        input.as_file().set_times(std::fs::FileTimes::new().set_modified(later)).unwrap();
        assert!(!input_unchanged(input.path(), 37, observed));
        let latest = Some(bald_input_generation_note::file_note(input.as_file(), &input.as_file().metadata().unwrap()));
        input.as_file().set_len(38).unwrap();
        assert!(!input_unchanged(input.path(), 37, latest));
    }
}
