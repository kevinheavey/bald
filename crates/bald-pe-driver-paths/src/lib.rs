pub mod binary;
pub mod inputs;
pub mod overlay;
pub mod scripts;
use anyhow::{Result, bail};
use bald_input_storage::par_collect_ok;
use bald_pe_extract_types::ParsedCoff;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};

/// Resolve the filename syntax used by `/DEFAULTLIB:` and `/NODEFAULTLIB:`.
/// MSVC appends `.lib` when the directive has no extension. Bald's PE path is
/// normally driven by MinGW-style GNU arguments, so retain its established
/// `lib<name>.a` fallback after the Windows spelling misses.
fn find_pe_default_library(
    name: &[u8],
    dirs: &[PathBuf],
    recorder: bald_input_cache_state::CacheRecorder<'_>,
    overlay: Option<&bald_vfs_overlay::Overlay>,
    mingw: bool,
) -> Result<(PathBuf, bool)> {
    let name = bald_input_file_name::restore(name);
    let name = name.as_ref();
    if name.is_empty() {
        bail!("/DEFAULTLIB has an empty library name");
    }
    let mut filename = name.to_vec();
    if !filename.contains(&b'.') {
        filename.extend_from_slice(b".lib");
    }
    let encoded = bald_input_file_name::encode(&filename);
    let path = bald_input_file_name::path(&encoded).into_owned();
    if let Some(overlay) = overlay {
        let mapped = self::overlay::find_file(&path, dirs, overlay, recorder);
        if bald_input_probe::exists(recorder, &mapped) {
            return Ok((mapped, true));
        }
    }
    if path.is_absolute() {
        let found = bald_input_probe::exists(recorder, &path);
        return Ok((path, found));
    }
    // As findFile in lld-link: a relative file in the working directory
    // takes precedence over the library search directories.
    if bald_input_probe::exists(recorder, &path) {
        return Ok((path, true));
    }
    for dir in dirs {
        let candidate = dir.join(&path);
        if bald_input_probe::exists(recorder, &candidate) {
            return Ok((candidate, true));
        }
    }
    if mingw && !filename.contains(&b'/') && !filename.contains(&b'\\') {
        let stem = path.file_stem().unwrap_or(path.as_os_str()).as_encoded_bytes();
        let mut mingw = b"lib".to_vec();
        mingw.extend_from_slice(stem);
        mingw.extend_from_slice(b".a");
        let encoded = bald_input_file_name::encode(&mingw);
        let mingw = bald_input_file_name::path(&encoded);
        for dir in dirs {
            let candidate = dir.join(mingw.as_ref());
            if bald_input_probe::exists(recorder, &candidate) {
                return Ok((candidate, true));
            }
        }
        if bald_input_probe::exists(recorder, mingw.as_ref()) {
            return Ok((mingw.into_owned(), true));
        }
    }
    // MSVC objects name `OLDNAMES` or `LIBCMT` where SDKs ship lower-case
    // files. Only when no directory holds the exact spelling, try lower case,
    // so a file whose name differs only in case never displaces it (LLD #126954).
    if let Some(lower) = path.to_str().map(str::to_ascii_lowercase).filter(|lower| path.as_os_str() != lower.as_str()) {
        let lower = PathBuf::from(lower);
        let mut found = std::iter::once(lower.clone()).chain(dirs.iter().map(|dir| dir.join(&lower)));
        if let Some(found) = found.find(|candidate| bald_input_probe::exists(recorder, candidate)) {
            return Ok((found, true));
        }
    }
    // Preserve the Windows spelling in the eventual diagnostic.
    Ok((path, false))
}

/// lld-link on a Unix host takes `/libpath:\dir\sub` literally. Read the
/// backslashes as separators, as link.exe-style command lines mean them, when
/// no directory has the literal name (LLD #55948).
pub fn backslash_dirs<'a>(
    dirs: &'a mut [PathBuf],
    lld_link: bool,
    recorder: bald_input_cache_state::CacheRecorder<'_>,
) -> &'a [PathBuf] {
    for dir in dirs.iter_mut().filter(|_| lld_link && !cfg!(windows)) {
        if let Some(text) = dir.to_str().filter(|text| text.contains('\\'))
            && !bald_input_probe::exists(recorder, dir)
        {
            *dir = PathBuf::from(text.replace('\\', "/"));
        }
    }
    dirs
}

/// Stage each path once while preserving every command-line occurrence. Input
/// storage is immutable for a link, so repeated objects can safely share bytes
/// without sharing mutable parser state or changing duplicate-symbol handling.
pub struct StagedInputs<'a> {
    pub data: Vec<&'a [u8]>,
    /// First and repeated command-line positions; empty for ordinary inputs.
    pub duplicates: Vec<(usize, usize)>,
}

pub fn load_unique_inputs<'a>(
    paths: &[PathBuf],
    load: impl Fn(&Path) -> Result<&'a [u8]> + Sync,
) -> Result<StagedInputs<'a>> {
    let mut unique = Vec::new();
    let mut seen = FxHashMap::default();
    let slots: Vec<_> = paths
        .iter()
        .map(|path| {
            *seen.entry(path).or_insert_with(|| {
                let index = unique.len();
                unique.push(path);
                index
            })
        })
        .collect();
    let loaded = par_collect_ok(unique.par_iter().map(|path| load(path)))?;
    // Reuse the existing path index rather than hash every input a second
    // time. Only repeated paths need duplicate tracking storage.
    let mut duplicates = Vec::new();
    if slots.len() != unique.len() {
        let mut first = vec![usize::MAX; unique.len()];
        for (position, &slot) in slots.iter().enumerate() {
            if first[slot] == usize::MAX {
                first[slot] = position;
            } else {
                duplicates.push((first[slot], position));
            }
        }
    }
    Ok(StagedInputs { data: slots.into_iter().map(|index| loaded[index]).collect(), duplicates })
}

// Input paths and search directories are fixed for a link. Cache filesystem
// identity across extraction restarts, while evaluating directive order afresh.
#[derive(Clone)]
struct ResolvedLibrary {
    path: PathBuf,
    spelling: Vec<u8>,
    found: bool,
}

#[derive(Default)]
pub struct DefaultLibraryCache {
    pub mingw: bool,
    overlay: Option<bald_vfs_overlay::Overlay>,
    loaded: bald_input_probe::CanonicalSet,
    loaded_names: FxHashSet<Vec<u8>>,
    resolved: FxHashMap<Vec<u8>, ResolvedLibrary>,
    /// Whether a command-line `/DEFAULTLIB` has been loaded.
    command_line_read: bool,
}
impl DefaultLibraryCache {
    pub fn with_overlay(overlay: Option<bald_vfs_overlay::Overlay>) -> Self {
        Self { overlay, ..Default::default() }
    }

    /// Mark a default library loaded and append it. A whole one also
    /// contributes each of its objects, as [`inputs::expand_whole_archives`] would.
    pub fn add<'a>(
        &mut self,
        (paths, datas): (&mut Vec<PathBuf>, &mut Vec<&'a [u8]>),
        (path, data, whole): (PathBuf, &'a [u8], bool),
        origins: &mut FxHashMap<PathBuf, u32>,
    ) -> Result<()> {
        self.mark_loaded(&path);
        let (mut new_paths, mut new_datas) = (vec![path], vec![data]);
        let mode = inputs::InputMode { whole, ..Default::default() };
        let thin = |member: &Path| bail!("thin member {} of an inferred library", member.display());
        let mut resources = Vec::new();
        let groups = &mut Default::default();
        inputs::expand_whole_archives(
            &mut new_paths,
            &mut new_datas,
            vec![mode],
            (origins, groups),
            &mut resources,
            thin,
        )?;
        if let Some((member, _)) = resources.first() {
            bail!("{}: a resource in an inferred library is not supported", member.display());
        }
        paths.append(&mut new_paths);
        datas.append(&mut new_datas);
        Ok(())
    }

    pub fn mark_loaded(&mut self, path: &Path) {
        self.loaded.insert(path);
        if let Some(name) = path.file_name() {
            self.loaded_names.insert(name.as_encoded_bytes().to_ascii_lowercase());
        }
    }
    fn resolve(
        &mut self,
        name: &[u8],
        dirs: &[PathBuf],
        recorder: bald_input_cache_state::CacheRecorder<'_>,
    ) -> Result<&ResolvedLibrary> {
        if !self.resolved.contains_key(name) {
            let (path, found) = find_pe_default_library(name, dirs, recorder, self.overlay.as_ref(), self.mingw)?;
            let spelling = path.as_os_str().as_encoded_bytes().to_ascii_lowercase();
            self.resolved.insert(name.to_vec(), ResolvedLibrary { path, spelling, found });
        }
        Ok(&self.resolved[name])
    }
}

/// Return the next new default library requested by the live objects, and
/// whether to link all of its members. This is
/// deliberately a stream evaluation rather than a set reduction: LLD/link.exe
/// load `foo` for `/DEFAULTLIB:foo /NODEFAULTLIB:foo`, but suppress it when the
/// two directives appear in the opposite order. `/INFERASANLIBS` libraries
/// follow every requested library, as [`bald_pe_asan_libs`] describes.
/// `objects_only`: only a library an object names, ahead of every other kind.
pub fn next_pe_default_library(
    objects: &[ParsedCoff<'_>],
    cache: &mut DefaultLibraryCache,
    dirs: &[PathBuf],
    suppress_all: bool,
    lld_link: bool,
    recorder: bald_input_cache_state::CacheRecorder<'_>,
    objects_only: bool,
) -> Result<Option<(PathBuf, String, bool)>> {
    // GNU ld ignores MSVC's default-library directives.
    if !lld_link {
        return Ok(None);
    }
    let mut visited_names: FxHashSet<Vec<u8>> = Default::default();
    let mut suppressed: FxHashSet<Vec<u8>> = Default::default();
    // lld-link reads the command line's `/DEFAULTLIB`s only after the inputs
    // and the libraries their directives name, so a library an object asks
    // for defines a name first. Once it has read them, all of them precede a
    // library a later directive names.
    let mut command_line: Vec<&[u8]> = Vec::new();
    let mut from_objects = None;
    let mut asan = bald_pe_asan_libs::Inference::default();
    // Every round reads every object's directives; only these kinds matter
    // here, picked out in parallel (serially, ~80 ms of Chromium's rounds).
    use bald_coff_directive_option::DirectiveOption::{DefaultLib, DisallowLib, InferAsanLibs, NoDefaultLib};
    let relevant = |option: &[u8]| [DefaultLib, NoDefaultLib, DisallowLib, InferAsanLibs].iter().any(|k| k.is(option));
    let directives: Vec<Vec<_>> =
        objects.par_iter().map(|object| object.directives().filter(|d| relevant(d.0)).collect()).collect();
    let mut recent: [&[u8]; 4] = [&[]; 4]; // Names `select` already took or refused.
    'objects: for (object, directives) in objects.iter().zip(&directives) {
        let deferred = object.name == COMMAND_LINE;
        for &(option, value) in directives {
            asan.observe(option, value, deferred, object.header.machine);
            if NoDefaultLib.is(option) || DisallowLib.is(option) {
                let Some(name) = value else {
                    bail!("{}: /NODEFAULTLIB is not allowed without a library name in .drectve", object.name);
                };
                // lld-link suppresses nothing for an empty name.
                if name.is_empty() {
                    continue;
                }
                let library = cache.resolve(name, dirs, recorder)?;
                let spelling = if deferred
                    && !library.found
                    && library.path.as_os_str().as_encoded_bytes() != library.spelling.as_slice()
                {
                    // LLD retries unresolved command-line suppressions after
                    // machine discovery, using the already folded spelling.
                    // Embedded directives have no second resolution pass.
                    let folded = name.to_ascii_lowercase();
                    cache.resolve(&folded, dirs, recorder)?.spelling.clone()
                } else {
                    library.spelling.clone()
                };
                suppressed.insert(spelling);
                continue;
            }
            if !DefaultLib.is(option) {
                continue;
            }
            // lld-link loads nothing for an empty name.
            let Some(name) = value.filter(|name| !name.is_empty()) else {
                continue;
            };
            if deferred {
                command_line.push(name);
                continue;
            }
            if recent.contains(&name) {
                continue;
            }
            let request = Request { name, source: &object.name, suppress_all, suppressed: &suppressed };
            if let Some(found) = request.select(cache, &mut visited_names, dirs, recorder)? {
                from_objects = Some(found);
                break 'objects;
            }
            recent.rotate_right(1);
            recent[0] = name;
        }
        // link.exe adds the runtime once it knows the CRT, before it searches
        // the libraries the CRT names: the static thunk replaces their `free`.
        if asan.requested() && objects_only {
            return Ok(None);
        }
        if asan.requested()
            && let Some(found) =
                infer_asan(&asan, cache, &mut visited_names, (dirs, recorder), (suppress_all, &suppressed))?
        {
            return Ok(Some(found));
        }
    }
    if objects_only {
        return Ok(from_objects.filter(|_| !cache.command_line_read).map(|(path, source)| (path, source, false)));
    }
    if from_objects.is_none() || cache.command_line_read {
        for name in command_line {
            let request = Request { name, source: COMMAND_LINE, suppress_all, suppressed: &suppressed };
            if let Some(found) = request.select(cache, &mut visited_names, dirs, recorder)? {
                cache.command_line_read = true;
                return Ok(Some((found.0, found.1, false)));
            }
        }
    }
    if from_objects.is_some() {
        return Ok(from_objects.map(|(path, source)| (path, source, false)));
    }
    // Every object's directives were read: none named a new library.
    infer_asan(&asan, cache, &mut visited_names, (dirs, recorder), (suppress_all, &suppressed))
}

/// Add the next default library and, if `batch`, those objects name after it
/// (each symbol still binds to the first defining library, as lld-link reads
/// them in turn): one extraction round, not one each. Whether any was added.
pub fn add_next_pe_default_libraries<'a>(
    objects: &[ParsedCoff<'_>],
    cache: &mut DefaultLibraryCache,
    (dirs, suppress_all, lld_link): (&[PathBuf], bool, bool),
    (recorder, batch): (bald_input_cache_state::CacheRecorder<'_>, bool),
    (paths, datas, origins): (&mut Vec<PathBuf>, &mut Vec<&'a [u8]>, &mut FxHashMap<PathBuf, u32>),
    read: impl Fn(&Path) -> Result<&'a [u8]>,
) -> Result<bool> {
    let mut added = false;
    while (batch || !added)
        && let Some((path, source, whole)) =
            next_pe_default_library(objects, cache, dirs, suppress_all, lld_link, recorder, added)?
    {
        let data = read(&path)
            .map_err(|e| e.context(format!("cannot read default library {} requested by {source}", path.display())))?;
        cache.add((paths, datas), (path, data, whole), origins)?;
        added = true;
    }
    Ok(added)
}

/// The next `/INFERASANLIBS` library not yet loaded, if any.
fn infer_asan(
    asan: &bald_pe_asan_libs::Inference,
    cache: &mut DefaultLibraryCache,
    visited_names: &mut FxHashSet<Vec<u8>>,
    (dirs, recorder): (&[PathBuf], bald_input_cache_state::CacheRecorder<'_>),
    (suppress_all, suppressed): (bool, &FxHashSet<Vec<u8>>),
) -> Result<Option<(PathBuf, String, bool)>> {
    for (name, whole) in asan.libraries(&cache.loaded_names) {
        let request = Request { name: name.as_bytes(), source: bald_pe_asan_libs::SOURCE, suppress_all, suppressed };
        if let Some((path, source)) = request.select(cache, visited_names, dirs, recorder)? {
            return Ok(Some((path, source, whole)));
        }
    }
    Ok(None)
}

/// The name the driver gives the object holding command-line directives.
const COMMAND_LINE: &str = bald_coff_types::SyntheticObject::CommandLine.name();

/// One `/DEFAULTLIB` request, as [`next_pe_default_library`] meets it.
struct Request<'r> {
    name: &'r [u8],
    source: &'r str,
    suppress_all: bool,
    suppressed: &'r FxHashSet<Vec<u8>>,
}

impl Request<'_> {
    /// The library this request loads, unless it names one already
    /// requested, loaded or suppressed.
    fn select(
        &self,
        cache: &mut DefaultLibraryCache,
        visited_names: &mut FxHashSet<Vec<u8>>,
        dirs: &[PathBuf],
        recorder: bald_input_cache_state::CacheRecorder<'_>,
    ) -> Result<Option<(PathBuf, String)>> {
        let name = self.name;
        let folded = name.iter().map(u8::to_ascii_lowercase).collect::<Vec<_>>();
        if self.suppress_all || !visited_names.insert(folded) {
            return Ok(None);
        }
        // A bare /DEFAULTLIB names an already supplied archive by its
        // filename, even when that archive lives outside every /LIBPATH.
        // Keep explicit path requests distinct.
        let bare = !name.contains(&b'/') && !name.contains(&b'\\');
        if bare && cache.loaded_names.contains(&name.to_ascii_lowercase()) {
            return Ok(None);
        }
        let library = cache.resolve(name, dirs, recorder)?.clone();
        if self.suppressed.contains(&library.spelling) || cache.loaded.contains(&library.path) {
            return Ok(None);
        }
        // link.exe gives an extensionless name `.lib`, as resolution does:
        // one that names no file on the search path names a supplied archive.
        let supplied = || [&name.to_ascii_lowercase()[..], b".lib"].concat();
        if !library.found && bare && !name.contains(&b'.') && cache.loaded_names.contains(&supplied()) {
            return Ok(None);
        }
        // Resolution already tested the selected file. Retain that result
        // instead of issuing a duplicate stat after every cache lookup.
        if !library.found {
            bail!("{}: cannot find default library `{}`", self.source, String::from_utf8_lossy(name));
        }
        Ok(Some((library.path, self.source.to_owned())))
    }
}

/// Retarget SDK paths once a regular command-line input supplies the machine.
/// Only paths added by the SDK policy participate; user /LIBPATHs stay exact.
pub fn retarget_sysroot(dirs: &mut [PathBuf], provisional: &[PathBuf], machine: u16) {
    let (arch, legacy) = match machine {
        0x14c => ("x86", ""),
        0xaa64 => ("arm64", "arm64"),
        _ => return,
    };
    for dir in dirs.iter_mut().filter(|dir| provisional.contains(dir)) {
        let replacement = match dir.file_name().and_then(|name| name.to_str()) {
            Some("x64") => arch,
            Some("amd64") => legacy,
            _ => continue,
        };
        dir.pop();
        if !replacement.is_empty() {
            dir.push(replacement);
        }
    }
}
