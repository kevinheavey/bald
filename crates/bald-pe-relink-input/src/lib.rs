//! A PE patch's changed inputs, as it reads them.
use bald_input_name::{MetadataIdentity, NoteTime};

/// A changed input: read whole, or mapped when past 1 GiB.
pub enum InputBytes {
    Owned(Vec<u8>),
    Mapped(memmap2::Mmap),
    Source(bald_input_cache_manifest::Source),
}

impl AsRef<[u8]> for InputBytes {
    fn as_ref(&self) -> &[u8] {
        match self {
            InputBytes::Owned(bytes) => bytes,
            InputBytes::Mapped(map) => map,
            InputBytes::Source(source) => source.bytes(),
        }
    }
}

/// The input at `path`, whose stat was `id`: its bytes, its time and its
/// content hash, refused if it changes while it is read. Large inputs
/// (rebuilt Debug libraries) are not hashed whole: the patches compare
/// their objects' digests. They are read in parallel, a handle per thread,
/// rather than mapped: hashing a mapped library faulted its pages in one by
/// one, two thirds of that pass's time. One past 1 GiB is mapped, not to
/// hold it all in memory.
pub fn read(
    par: &bald_par::Par,
    path: &str,
    id: MetadataIdentity,
    budget: u64,
) -> Result<(InputBytes, NoteTime, u64), String> {
    let changed = || format!("{path} changed while it was read");
    if id.size < 4 << 20 {
        let (data, time) = bald_input_cache_io::read_stable_patch_candidate(path, id, budget).ok_or_else(changed)?;
        let digest = bald_input_fingerprint::probe_hash(&data);
        return Ok((InputBytes::Owned(data), time, digest));
    }
    let (file, time) = bald_input_cache_io::open_stable_patch_candidate(path, id).ok_or_else(changed)?;
    let data = if id.size > 1 << 30 {
        // SAFETY: a read-only map of an input whose identity was just
        // checked; the patch only reads it.
        InputBytes::Mapped(unsafe { memmap2::Mmap::map(&file) }.map_err(|_| format!("cannot map {path}"))?)
    } else {
        let data = read_whole(par, &file, id.size)
            .filter(|_| bald_input_cache_io::stat_file(&file) == Some(id))
            .ok_or_else(changed)?;
        InputBytes::Owned(data)
    };
    Ok((data, time, bald_input_fingerprint::UNKNOWN_CONTENT_HASH))
}

/// Whether `data`, the input now at `new`, differs from the one the last link
/// read at `old`, of the size and hash `was`, only in the name of the directory
/// rustc makes for each link. For `windows-gnu` it has dlltool write the import
/// library of each `raw-dylib` block there, whose symbols dlltool names after
/// the library's path (`_head_tmp_rustcAb12Cd_user32_dll_imports_lib`).
/// Only the library's own members use these names.
pub fn only_names_its_directory(data: &[u8], (old, new): (&str, &str), was: (u64, u64)) -> bool {
    let (Some(old), Some(new)) = (rustc_directory(old), rustc_directory(new)) else { return false };
    if old == new || data.len() as u64 != was.0 || was.1 == bald_input_fingerprint::UNKNOWN_CONTENT_HASH {
        return false;
    }
    let mut data = data.to_vec();
    let places: Vec<usize> = memchr::memmem::find_iter(&data, new).collect();
    for at in places {
        data[at..at + new.len()].copy_from_slice(old);
    }
    bald_input_fingerprint::probe_hash(&data) == was.1
}

/// The name, `rustcXXXXXX`, of the directory rustc made for one link, if
/// `path` is in it.
fn rustc_directory(path: &str) -> Option<&[u8; 11]> {
    let (directory, _) = path.rsplit_once(['/', '\\'])?;
    let name = directory.rsplit(['/', '\\']).next()?;
    let random = name.strip_prefix("rustc")?;
    random.bytes().all(|byte| byte.is_ascii_alphanumeric()).then(|| name.as_bytes().try_into().ok())?
}

fn read_whole(par: &bald_par::Par, file: &std::fs::File, size: u64) -> Option<Vec<u8>> {
    use rayon::prelude::*;
    let mut data = vec![0u8; usize::try_from(size).ok()?];
    let reads = bald_parallel_reads::ParallelReads::new(file);
    par.chunks_mut(&mut data, 1 << 20)
        .enumerate()
        .try_for_each(|(k, chunk)| reads.read_exact_at(chunk, (k << 20) as u64))
        .ok()?;
    Some(data)
}

/// A changed `.res` input: the resources object built again from the full
/// link's `.res` files (`bald_pe_incr_files::ResourceInputs`), the changed
/// ones as read, stands in `changed` for them as `<resources>`, which the
/// patch lays out as it does a changed object. A version bump changes the
/// version resource, and nothing else.
pub fn rebuild_resources(
    par: &bald_par::Par,
    changed: &mut std::collections::BTreeMap<String, InputBytes>,
    cache: bald_input_cache_state::CacheRead<'_>,
    recorder: bald_input_cache_state::CacheRecorder<'_>,
    options: &bald_args_pe::PeArgs,
) -> Result<(), String> {
    let resources: Vec<String> = (changed.iter())
        .filter(|(_, data)| bald_coff::is_resource(data.as_ref()))
        .map(|(name, _)| name.clone())
        .collect();
    if resources.is_empty() {
        return Ok(());
    }
    let recorded = bald_pe_incr_files::read_resources(cache)
        .ok_or("a .res input changed, and the full link built its resources from more than .res files")?;
    let mut files = Vec::new();
    let mut found = Vec::new();
    for path in &recorded.paths {
        let name = bald_input_name::stable_input_name(path);
        let bytes = match changed.get(name.as_ref()).or_else(|| changed.get(path)) {
            Some(data) => {
                found.push(if changed.contains_key(name.as_ref()) { name.into_owned() } else { path.clone() });
                data.as_ref().to_vec()
            }
            None => std::fs::read(path).map_err(|_| format!("cannot read {path}"))?,
        };
        files.push((std::path::PathBuf::from(path), bytes));
    }
    found.sort_unstable();
    if found != resources {
        return Err("the changed .res inputs are not the full link's".into());
    }
    let views: Vec<(std::path::PathBuf, &[u8])> =
        files.iter().map(|(path, bytes)| (path.clone(), &bytes[..])).collect();
    let mut warnings = Vec::new();
    let object = bald_pe_resources::resources::build_inputs(
        par,
        &views,
        &|path| std::fs::read(path),
        &mut [],
        options,
        recorded.machine,
        (recorded.dll, recorded.lld_mingw),
        recorder,
        &mut warnings,
    )
    .map_err(|error| format!("cannot build the resources again: {error}"))?
    .ok_or("the .res inputs no longer hold resources")?;
    if !warnings.is_empty() {
        return Err("building the resources again warns".into());
    }
    for name in &resources {
        changed.remove(name);
    }
    changed.insert(bald_coff_types::SyntheticObject::Resources.name().to_owned(), InputBytes::Owned(object));
    Ok(())
}
