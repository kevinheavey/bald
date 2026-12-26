mod asan;
pub mod binary;
pub mod option_files;
pub mod overlay;
pub mod scripts;
use bald_input_cache_state::CacheRecorder;
/// [`DefaultLibraryCache::speller`]'s resolution of library names.
pub type Speller<'r> = Box<dyn Fn(&[u8]) -> Vec<u8> + Send + Sync + 'r>;
use anyhow::{Result, bail};
use bald_coff_directive_option::DirectiveOption;
use bald_input_storage::par_collect_ok;
use bald_par::{Par, ParIteratorExt};
use bald_pe_driver_inputs as inputs;
use bald_pe_extract_types::ParsedCoff;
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
    par: &Par,
    paths: &[PathBuf],
    load: impl Fn(&Par, &Path) -> Result<&'a [u8]> + Sync,
) -> Result<StagedInputs<'a>> {
    use rayon::iter::ParallelIterator as _;
    let mut unique: Vec<&Path> = Vec::new();
    let mut seen = FxHashMap::default();
    let hashed: Vec<_> = par.iter(paths).map(|path| (path, bald_input_probe::HashedPath::new(path))).collect();
    let slots: Vec<_> = hashed
        .into_iter()
        .map(|(path, hashed)| {
            *seen.entry(hashed).or_insert_with(|| {
                let index = unique.len();
                unique.push(path);
                index
            })
        })
        .collect();
    let loaded = par_collect_ok(par, par.iter(&unique).map_par(|par, path| load(par, path)))?;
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LibraryMode {
    Lazy,
    Whole,
    Promote,
}

#[derive(Default)]
pub struct DefaultLibraryCache {
    pub whole_bitcode: bald_coff_archive::BitcodeMembers,
    pub mingw: bool,
    overlay: Option<std::sync::Arc<bald_vfs_overlay::Overlay>>,
    loaded: bald_input_probe::CanonicalSet,
    // A default directive is revisited for each new library. The path
    // returned by resolve is stable. Avoid opening that same file again
    // for canonicalization on every round. Aliases still use loaded.
    inferred: FxHashSet<PathBuf>,
    loaded_names: FxHashSet<Vec<u8>>,
    /// The file names of the libraries the command line gives, which lld-link
    /// takes a bare `/DEFAULTLIB` to name; a default library's are not.
    supplied_names: FxHashSet<Vec<u8>>,
    /// The last scan's requests for libraries that are not found: errors
    /// unless a library its round adds drops the objects that made them.
    pub missing: Vec<String>,
    asan_archives: bald_pe_asan_libs::Archives,
    resolved: FxHashMap<Vec<u8>, ResolvedLibrary>,
    /// Whether a command-line `/DEFAULTLIB` has been loaded.
    command_line_read: bool,
    /// The archives loaded whole, as their paths were given.
    pub whole: FxHashSet<PathBuf>,
}
impl DefaultLibraryCache {
    pub fn with_overlay(overlay: Option<bald_vfs_overlay::Overlay>) -> Self {
        Self { overlay: overlay.map(std::sync::Arc::new), ..Default::default() }
    }

    /// Append a new library and return its input slot. A whole archive contributes
    /// each of its objects, including when an existing ASan thunk is made whole.
    pub fn add<'a>(
        &mut self,
        par: &Par,
        (paths, datas): (&mut Vec<PathBuf>, &mut Vec<&'a [u8]>),
        (path, data, mode): (PathBuf, &'a [u8], LibraryMode),
        origins: &mut FxHashMap<PathBuf, u32>,
    ) -> Result<Option<usize>> {
        let whole = mode != LibraryMode::Lazy;
        if mode == LibraryMode::Promote {
            self.asan_archives.promote(&path);
            self.whole.insert(path.clone());
        } else {
            self.inferred.insert(path.clone());
            self.note_loaded(&path, whole);
        }
        let (mut new_paths, mut new_datas) = (vec![path], vec![data]);
        let mut resources = Vec::new();
        inputs::expand_whole_archives(
            par,
            &mut new_paths,
            &mut new_datas,
            vec![inputs::InputMode { whole, ..Default::default() }],
            (origins, &mut Default::default(), &mut self.whole_bitcode),
            &mut resources,
            |member| bail!("thin member {} of an inferred library", member.display()),
        )?;
        if let Some((member, _)) = resources.first() {
            bail!("{}: a resource in an inferred library is not supported", member.display());
        }
        if mode == LibraryMode::Promote {
            // Keep the archive's original slot and append only its eager members.
            new_paths.pop();
            new_datas.pop();
        }
        let slot = (mode != LibraryMode::Promote).then(|| paths.len() + new_paths.len() - 1);
        paths.append(&mut new_paths);
        datas.append(&mut new_datas);
        Ok(slot)
    }

    /// Record the original filenames before LTCG partitions mixed inputs.
    pub fn mark_inputs(&mut self, paths: &[PathBuf], datas: &[&[u8]], modes: &[inputs::InputMode]) {
        for ((path, data), mode) in paths.iter().zip(datas).zip(modes) {
            if bald_coff_archive::is_archive(data) {
                self.mark_loaded(path, mode.whole);
            }
        }
    }

    /// Look at the paths loaded by every worker, ahead of the requests.
    pub fn index_loaded(&mut self, par: &Par) {
        self.loaded.index(par);
    }
    pub fn mark_loaded(&mut self, path: &Path, whole: bool) {
        if let Some(name) = self.note_loaded(path, whole) {
            self.supplied_names.insert(name);
        }
    }
    /// The C2 selection pass also consumes default archives. Preserve
    /// the distinction between a resolved path and a supplied filename.
    pub fn mark_inferred(&mut self, path: &Path) {
        self.inferred.insert(path.to_owned());
        self.note_loaded(path, false);
    }

    fn note_loaded(&mut self, path: &Path, whole: bool) -> Option<Vec<u8>> {
        self.loaded.insert(path);
        if whole {
            self.whole.insert(path.to_path_buf());
        }
        if let Some(name) = path.file_name() {
            let name = name.as_encoded_bytes().to_ascii_lowercase();
            self.asan_archives.record(path, &name, whole);
            self.loaded_names.insert(name.clone());
            return Some(name);
        }
        None
    }
    /// The path a directive's library name resolves to, lowercase as
    /// [`Self::resolve`] spells it (empty for none), memoized for each name.
    pub fn speller<'r>(&self, dirs: &[PathBuf], recorder: CacheRecorder<'r>) -> Speller<'r> {
        let (dirs, overlay, mingw) = (dirs.to_vec(), self.overlay.clone(), self.mingw);
        type Memo = bald_par::Mutex<FxHashMap<Vec<u8>, Vec<u8>>>;
        let memo = Memo::default();
        // Tens of thousands of objects ask for the same few names: with one
        // memo for all, workers queued for it, 37 ms of Chromium's link.
        let own: Vec<Memo> = (0..=rayon::current_num_threads()).map(|_| Memo::default()).collect();
        Box::new(move |name: &[u8]| {
            let own = &own[rayon::current_thread_index().map_or(0, |worker| worker + 1) % own.len()];
            if let Some(known) = own.with(|own| own.get(name).cloned()) {
                return known;
            }
            let spell = || find_pe_default_library(name, &dirs, recorder, overlay.as_deref(), mingw);
            let spelling = |(path, _): (PathBuf, bool)| path.as_os_str().as_encoded_bytes().to_ascii_lowercase();
            let found = memo.with(|memo| {
                memo.entry(name.to_vec()).or_insert_with(|| spell().map_or_else(|_| Vec::new(), spelling)).clone()
            });
            own.with(|own| own.insert(name.to_vec(), found.clone()));
            found
        })
    }
    fn resolve(
        &mut self,
        name: &[u8],
        dirs: &[PathBuf],
        recorder: bald_input_cache_state::CacheRecorder<'_>,
    ) -> Result<&ResolvedLibrary> {
        if !self.resolved.contains_key(name) {
            let (path, found) = find_pe_default_library(name, dirs, recorder, self.overlay.as_deref(), self.mingw)?;
            let spelling = path.as_os_str().as_encoded_bytes().to_ascii_lowercase();
            self.resolved.insert(name.to_vec(), ResolvedLibrary { path, spelling, found });
        }
        Ok(&self.resolved[name])
    }
}

/// The directives of a round's objects that ask for a default library or
/// suppress one, by object, for [`next_pe_default_library`] to go through.
pub struct LibraryRequests<'o> {
    objects: Vec<(&'o str, u16, Vec<Directive<'o>>)>,
    /// Whether any is an `/INFERASANLIBS`: what that adds depends on the
    /// libraries loaded so far, so each walk starts again.
    infers: bool,
    walk: Walk<'o>,
}

/// How far [`next_pe_default_library`] is. A request passed loads nothing
/// later either: the libraries loaded, suppressed and visited only grow.
#[derive(Default)]
struct Walk<'o> {
    /// The object and the directive of it to go on with.
    next: (usize, usize),
    visited: FxHashSet<Vec<u8>>,
    suppressed: FxHashSet<Vec<u8>>,
    command_line: Vec<&'o [u8]>,
    /// How many of `command_line` were tried, and their names.
    tried: usize,
    tried_names: FxHashSet<Vec<u8>>,
}
type Directive<'o> = (DirectiveOption, Option<&'o [u8]>);

impl<'o> From<Vec<(&'o str, u16, Vec<Directive<'o>>)>> for LibraryRequests<'o> {
    fn from(objects: Vec<(&'o str, u16, Vec<Directive<'o>>)>) -> Self {
        let mut directives = objects.iter().flat_map(|(_, _, directives)| directives);
        let infers = directives.any(|&(option, _)| option == DirectiveOption::InferAsanLibs);
        Self { objects, infers, walk: Walk::default() }
    }
}

impl<'o> LibraryRequests<'o> {
    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }
    pub fn of(par: &Par, objects: &'o [ParsedCoff<'_>]) -> Self {
        use DirectiveOption::{DefaultLib, DisallowLib, InferAsanLibs, NoDefaultLib};
        let relevant = DefaultLib.mask() | NoDefaultLib.mask() | DisallowLib.mask() | InferAsanLibs.mask();
        // Asking again for a library, or not to load it, changes nothing: only
        // the first object to do so counts, of all but the command line's.
        let asked = |object: &'o ParsedCoff<'_>| {
            let directives = object.directives_of(relevant);
            directives.map(move |directive| (object.name.as_str(), object.header.machine, directive))
        };
        let firsts = bald_coff_distinct_directives::firsts(par, objects, asked, |&(name, machine, directive)| {
            ((name == COMMAND_LINE).then_some(name), machine, directive.0 as u32, directive.1)
        });
        let mut requests: Vec<(&str, u16, Vec<Directive<'_>>)> = Vec::new();
        for (name, machine, directive) in firsts {
            match requests.last_mut().filter(|last| last.0 == name) {
                Some(last) => last.2.push(directive),
                None => requests.push((name, machine, vec![directive])),
            }
        }
        Self::from(requests)
    }
}

/// Select the next library in directive order. A suppression only applies
/// to later requests for that library, including ASan inference.
pub fn next_pe_default_library(
    requests: &mut LibraryRequests<'_>,
    cache: &mut DefaultLibraryCache,
    dirs: &[PathBuf],
    suppress_all: bool,
    lld_link: bool,
    recorder: bald_input_cache_state::CacheRecorder<'_>,
) -> Result<Option<(PathBuf, String, LibraryMode)>> {
    // GNU ld ignores MSVC's default-library directives.
    if !lld_link {
        return Ok(None);
    }
    let LibraryRequests { objects, infers, walk } = requests;
    if *infers {
        *walk = Walk::default();
    }
    if walk.next == (0, 0) {
        cache.missing.clear();
    }
    // lld-link reads the command line's `/DEFAULTLIB`s only after the inputs
    // and the libraries their directives name, so a library an object asks
    // for defines a name first. Once it has read them, all of them precede a
    // library a later directive names.
    let mut from_objects = None;
    let mut asan = bald_pe_asan_libs::Inference::default();
    let mut checked_asan = None;
    use DirectiveOption::{DefaultLib, DisallowLib, NoDefaultLib};
    let mut recent: [&[u8]; 4] = [&[]; 4]; // Names `select` already took or refused.
    'objects: while let Some((object, machine, object_directives)) = objects.get(walk.next.0) {
        let deferred = *object == COMMAND_LINE;
        while let Some(&(option, value)) = object_directives.get(walk.next.1) {
            let at = walk.next;
            walk.next.1 += 1;
            asan.observe(option, value, deferred, *machine);
            if option == NoDefaultLib || option == DisallowLib {
                let Some(name) = value else {
                    bail!("{}: /NODEFAULTLIB is not allowed without a library name in .drectve", object);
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
                walk.suppressed.insert(spelling);
                continue;
            }
            if option != DefaultLib {
                continue;
            }
            let Some(name) = value else {
                continue;
            };
            if deferred {
                walk.command_line.push(name);
                continue;
            }
            if !name.is_empty() && recent.contains(&name) {
                continue;
            }
            let request = Request { name, source: object, suppress_all, suppressed: &walk.suppressed };
            if let Some(found) = request.select(cache, &mut walk.visited, dirs, recorder)? {
                from_objects = Some((found, at, name));
                break 'objects;
            }
            recent.rotate_right(1);
            recent[0] = name;
        }
        // Add the thunk before searching the CRT's dependencies. Check once
        // per inference state: the set of loaded libraries is fixed in this round.
        if !suppress_all && asan.requested() && checked_asan != Some(asan) {
            checked_asan = Some(asan);
            if !asan.has_default_requests(
                &cache.loaded_names,
                objects.iter().flat_map(|(_, _, directives)| directives).copied(),
            ) && let Some(found) =
                asan::infer(&asan, cache, &mut walk.visited, (dirs, recorder), (suppress_all, &walk.suppressed))?
            {
                return Ok(Some(found));
            }
        }
        walk.next = (walk.next.0 + 1, 0);
    }
    if from_objects.is_none() || cache.command_line_read {
        while let Some(&name) = walk.command_line.get(walk.tried) {
            walk.tried += 1;
            if walk.visited.contains(&name.to_ascii_lowercase()) {
                continue;
            }
            let request = Request { name, source: COMMAND_LINE, suppress_all, suppressed: &walk.suppressed };
            if let Some(found) = request.select(cache, &mut walk.tried_names, dirs, recorder)? {
                cache.command_line_read = true;
                // The object's request comes up again.
                if let Some((_, at, name)) = from_objects {
                    walk.visited.remove(&name.to_ascii_lowercase());
                    walk.next = at;
                }
                return Ok(Some((found.0, found.1, LibraryMode::Lazy)));
            }
        }
    }
    if from_objects.is_some() {
        return Ok(from_objects.map(|((path, source), ..)| (path, source, LibraryMode::Lazy)));
    }
    // All ordinary default-library requests have been processed.
    if *infers {
        walk.visited.extend(walk.tried_names.drain());
    }
    asan::infer(&asan, cache, &mut walk.visited, (dirs, recorder), (suppress_all, &walk.suppressed))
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
        if bare && cache.supplied_names.contains(&name.to_ascii_lowercase()) {
            return Ok(None);
        }
        let library = cache.resolve(name, dirs, recorder)?.clone();
        if self.suppressed.contains(&library.spelling)
            || cache.inferred.contains(&library.path)
            || cache.loaded.contains(&library.path)
        {
            return Ok(None);
        }
        // link.exe gives an extensionless name `.lib`, as resolution does:
        // one that names no file on the search path names a supplied archive.
        let supplied = || [&name.to_ascii_lowercase()[..], b".lib"].concat();
        if !library.found && bare && !name.contains(&b'.') && cache.supplied_names.contains(&supplied()) {
            return Ok(None);
        }
        // Resolution already tested the selected file. Retain that result
        // instead of issuing a duplicate stat after every cache lookup.
        if !library.found {
            let name = String::from_utf8_lossy(name);
            cache.missing.push(format!("{}: cannot find default library `{name}`", self.source));
            return Ok(None);
        }
        Ok(Some((library.path, self.source.to_owned())))
    }
}

#[test]
fn one_walk_finds_the_libraries_that_walks_from_the_start_do() {
    use DirectiveOption::{DefaultLib, DisallowLib, InferAsanLibs, NoDefaultLib};
    let dir = tempfile::tempdir().unwrap();
    for library in ["a.lib", "b.lib", "c.lib", "d.lib", "libcmt.lib", "clang_rt.asan_dynamic-x86_64.lib"] {
        std::fs::write(dir.path().join(library), library).unwrap();
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink(dir.path().join("a.lib"), dir.path().join("alias.lib")).unwrap();
    let names = [
        "a",
        "a.lib",
        "A",
        "b",
        "B.LIB",
        "c",
        "d",
        "D",
        "gone",
        "GONE",
        "missing.lib",
        "alias",
        "supplied",
        "libcmt",
        "",
    ];
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    let mut most = 0;
    for case in 0..2000 {
        // Each round's objects, with the command line's anywhere in them.
        let rounds: Vec<Vec<_>> = (0..1 + random(3))
            .map(|_| {
                let command_line = random(4);
                let directives = |random: &mut dyn FnMut(usize) -> usize| {
                    let name = names[random(names.len() - usize::from(case % 4 != 0))].as_bytes();
                    match random(12) {
                        0 => (NoDefaultLib, Some(name)),
                        1 => (DisallowLib, Some(name)),
                        2 if case % 5 == 0 => (InferAsanLibs, None),
                        _ => (DefaultLib, Some(name)),
                    }
                };
                (0..4)
                    .map(|at| {
                        let object = if at == command_line { COMMAND_LINE } else { ["x.obj", "y.obj"][random(2)] };
                        (object, 0x8664, (0..random(7)).map(|_| directives(&mut random)).collect::<Vec<_>>())
                    })
                    .collect()
            })
            .collect();
        let suppress_all = random(20) == 0;
        let run = |afresh: bool| {
            let (mut cache, mut log) = (DefaultLibraryCache::default(), Vec::new());
            cache.mark_loaded(Path::new("supplied.lib"), false);
            for objects in &rounds {
                let mut requests = LibraryRequests::from(objects.clone());
                let mut added = 0;
                loop {
                    let dirs = [dir.path().to_path_buf()];
                    let recorder = CacheRecorder::disabled();
                    match next_pe_default_library(&mut requests, &mut cache, &dirs, suppress_all, true, recorder) {
                        Ok(Some((path, source, mode))) => {
                            if mode == LibraryMode::Promote {
                                cache.asan_archives.promote(&path);
                            } else {
                                cache.inferred.insert(path.clone());
                                cache.note_loaded(&path, mode == LibraryMode::Whole);
                            }
                            log.push(format!("{} {source} {}", path.display(), mode == LibraryMode::Lazy));
                            added += 1;
                        }
                        Ok(None) => break,
                        Err(error) => {
                            log.push(error.to_string());
                            return log;
                        }
                    }
                    if afresh {
                        requests = LibraryRequests::from(objects.clone());
                    }
                }
                // Libraries not found matter only where a round adds none.
                if added == 0 {
                    log.append(&mut cache.missing);
                }
                log.push(added.to_string());
            }
            log
        };
        let log = run(false);
        assert_eq!(log, run(true), "{rounds:?}");
        most = most.max(log.len());
    }
    assert!(most > 6);
}
