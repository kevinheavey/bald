use anyhow::Result;
use bald_args_elf::LinkArgs;
use bald_dynamic::SharedObject;
use bald_elf_types::Arch;
use bald_input_load::InputContext;
use bald_layout_dyn_common::needed::{Found, NeededLibraries};
use bald_par::ParIteratorExt;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{VecDeque, hash_map::Entry};
use std::io::Write as _;
use std::path::{Path, PathBuf};
#[derive(Clone, Copy, PartialEq, Eq)]
enum By {
    Line(usize),
    Loaded(usize),
}
enum Probe<'link> {
    Unusable,
    /// Usable, but passed over in the first pass (see `compatible`).
    Deferred(Box<SharedObject<'link>>),
    /// Loaded as `libraries[index]`; `compatible` says whether the first
    /// pass takes it.
    Loaded(usize, bool),
}
/// A library the search found: a new one, or one loaded already, which
/// GNU ld recognizes as the same file and does not load again.
enum Hit<'link> {
    New(Box<SharedObject<'link>>, bool, PathBuf),
    Loaded(usize),
}
/// Many indirect libraries can be sought along the same rpath. After
/// eight distinct probes, try listing a small directory once. Bound both
/// the predicted cost and the work if its size understates the contents.
enum Directory {
    Missing,
    Probing(u8),
    Direct,
    Listed(FxHashSet<Vec<u8>>),
}

impl Directory {
    fn excludes(&mut self, dir: &Path, file: &Path) -> bool {
        if let Self::Probing(count) = self {
            if *count < 8 {
                *count += 1;
                return false;
            }
            *self = Self::read(dir).map_or(Self::Direct, Self::Listed);
        }
        let Self::Listed(entries) = self else { return false };
        let Some(name) = file.file_name() else { return false };
        let bytes = name.as_encoded_bytes();
        // Keep probing listed names, including symlinks. A volume may
        // fold ASCII case, and its treatment of other bytes can vary.
        if !bytes.is_ascii() {
            return false;
        }
        if bytes.iter().any(u8::is_ascii_uppercase) {
            !entries.contains(&bytes.to_ascii_lowercase())
        } else {
            !entries.contains(bytes)
        }
    }

    fn read(dir: &Path) -> Option<FxHashSet<Vec<u8>>> {
        if std::fs::metadata(dir).ok()?.len() > 8192 {
            return None;
        }
        Self::collect(std::fs::read_dir(dir).ok()?.map(|entry| entry.map(|entry| entry.file_name())))
    }

    fn collect(names: impl Iterator<Item = std::io::Result<std::ffi::OsString>>) -> Option<FxHashSet<Vec<u8>>> {
        let mut entries = FxHashSet::default();
        for (i, name) in names.enumerate() {
            let name = name.ok()?;
            if i >= 256 || !name.as_encoded_bytes().is_ascii() {
                return None;
            }
            entries.insert(name.as_encoded_bytes().to_ascii_lowercase());
        }
        Some(entries)
    }
}

/// Ordered directories for indirect libraries. Probing a file mutates
/// the search cache, but does not change any of these lists.
struct Locations {
    rpath_link: Vec<PathBuf>,
    rpath: Vec<PathBuf>,
    environment: Vec<PathBuf>,
    /// The scripts' `SEARCH_DIR`s in the order GNU ld adds them: the `-T`
    /// scripts', the default script's unless one replaced it, then those
    /// of the scripts read as inputs. `-L` directories are not searched.
    search_dirs: Vec<PathBuf>,
    ld_so_conf: Option<Vec<PathBuf>>,
}
struct Search<'s, 'link> {
    input_context: &'s InputContext<'link>,
    line: &'s [&'s SharedObject<'link>],
    target: (u16, bool, bool),
    lib: &'static str,
    // The probe table keeps its own copies. Reuse this allocation
    // while trying each candidate along the search path.
    candidate: PathBuf,
    sysroot: String,
    probes: FxHashMap<PathBuf, Probe<'link>>,
    /// A failed probe can reveal a missing directory. Repeated searches
    /// of a small directory can also share its listing.
    dirs: FxHashMap<PathBuf, Directory>,
    /// The (device, inode) of each library on the line, read on first use.
    #[cfg(unix)]
    line_files: Option<Vec<Option<(u64, u64)>>>,
}
/// Load what the shared libraries `dsos` need, transitively, when GNU ld
/// would: a final link run as GNU ld (not ld.lld) that checks shared
/// libraries' undefined references. `--allow-shlib-undefined` (a shared
/// library's default) has GNU ld skip them.
pub fn load<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    dsos: &[&SharedObject<'link>],
) -> Result<NeededLibraries<'link>> {
    let check = args.elf.checks_shlib_undefined();
    if args.elf.linking.ld_lld || !check && !dsos.iter().any(|dso| dso.copy_needed) {
        return Ok(NeededLibraries::default());
    }
    search(par, input_context, args, dsos, |dso| check || dso.copy_needed, |dso| !dso.as_needed)
}
/// `--copy-dt-needed-entries`: what the shared libraries read under it
/// need, transitively, found as GNU ld finds them for [`load`]. They join
/// the link after its inputs, `--as-needed`, binding its references and
/// needed only if they do (GNU ld's DT_NEEDED class of library).
pub fn copied<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    dsos: &[&SharedObject<'link>],
    kept: &[bool],
) -> Result<Vec<SharedObject<'link>>> {
    let retained = first_retention(dsos, kept);
    let found = search(par, input_context, args, dsos, |dso| dso.copy_needed && retained(dso), &retained)?;
    let mut libraries = found.libraries;
    for library in &mut libraries {
        library.as_needed = true;
        library.copied_dependency = true;
    }
    Ok(libraries)
}

// Extra tables on a small command line cost more than walking it.
const INDEX_LIBRARIES: usize = 32;

/// A repeated reference to the same input gets its first decision.
fn first_retention<'link>(dsos: &[&SharedObject<'link>], kept: &[bool]) -> impl Fn(&SharedObject<'link>) -> bool {
    let mut positions = FxHashMap::default();
    if dsos.len() >= INDEX_LIBRARIES {
        positions.reserve(dsos.len());
        for (i, &dso) in dsos.iter().enumerate() {
            positions.entry(std::ptr::from_ref(dso)).or_insert(i);
        }
    }
    move |dso| {
        let index = if positions.is_empty() {
            dsos.iter().position(|other| std::ptr::eq(*other, dso))
        } else {
            positions.get(&std::ptr::from_ref(dso)).copied()
        };
        index.is_some_and(|i| kept[i])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Provider {
    Retained,
    SetAside(usize),
}

/// A retained library wins under either spelling. Otherwise GNU ld
/// tries the first matching input, even if it was set aside.
fn line_providers<'link>(
    dsos: &[&SharedObject<'link>],
    retained: &impl Fn(&SharedObject<'link>) -> bool,
) -> impl FnMut(&[u8], usize) -> Option<Provider> {
    let build = move || {
        let mut line = FxHashMap::default();
        line.reserve(dsos.len().saturating_mul(2));
        for (index, &dso) in dsos.iter().enumerate() {
            let present = retained(dso);
            let name = dso.name.as_bytes();
            let soname = dso.soname.as_slice();
            for spelling in std::iter::once(soname).chain((name != soname).then_some(name)) {
                if present {
                    line.insert(spelling, Provider::Retained);
                } else {
                    line.entry(spelling).or_insert(Provider::SetAside(index));
                }
            }
        }
        line
    };
    let mut index = None;
    move |name, probes| {
        // Count distinct searches, including those from indirect inputs.
        // A long dependency list can name the same library repeatedly.
        if dsos.len() >= INDEX_LIBRARIES && probes >= 16 {
            return index.get_or_insert_with(&build).get(name).copied();
        }
        let mut first = None;
        for (index, &dso) in dsos.iter().enumerate() {
            if dso.soname.as_slice() == name || dso.name.as_bytes() == name {
                if retained(dso) {
                    return Some(Provider::Retained);
                }
                first.get_or_insert(Provider::SetAside(index));
            }
        }
        first
    }
}

/// Look for the DT_NEEDED entries of the libraries `seed` picks, and of
/// what they load.
fn search<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    dsos: &[&SharedObject<'link>],
    seed: impl Fn(&SharedObject<'link>) -> bool,
    retained: impl Fn(&SharedObject<'link>) -> bool,
) -> Result<NeededLibraries<'link>> {
    let Some(first) = dsos.first() else {
        return Ok(NeededLibraries::default());
    };
    let target = (first.e_machine, first.elf32, first.big_endian);
    let Some(arch) = Arch::from_ident(target.0, target.1, target.2) else {
        return Ok(NeededLibraries::default());
    };
    let sysroot = (args.elf.linking.sysroot.as_deref())
        .map(|root| root.to_string_lossy().trim_end_matches('/').to_string())
        .unwrap_or_default();
    let rpath_link = bald_elf_needed_paths::host_option_lists(&args.elf.dynamic.rpath_link)?;
    let rpath = bald_elf_needed_paths::option_lists(&args.common.rpath, &sysroot)?;
    let mut environment = Vec::new();
    if bald_elf_needed_paths::native(arch) {
        let mut variables = vec![bald_env::Var::LdLibraryPath];
        if rpath_link.is_empty() && rpath.is_empty() {
            variables.insert(0, bald_env::Var::LdRunPath);
        }
        for variable in variables {
            if let Some(value) = bald_env::get(variable)
                && !value.is_empty()
            {
                environment.extend(
                    bald_input_file_name::split_paths::<{ bald_elf_needed_paths::HOST_LIST_SEPARATOR }>(&value),
                );
            }
        }
    }
    let default_dirs = if args.elf.script.replaces_default_script {
        Vec::new()
    } else {
        bald_elf_needed_paths::default_dirs(arch, &sysroot)
    };
    let mut locations = Locations {
        rpath_link,
        rpath,
        environment,
        search_dirs: (args.elf.script.search_dirs.iter())
            .cloned()
            .chain(default_dirs.into_iter().map(PathBuf::from))
            .chain(input_context.search_dirs())
            .collect(),
        ld_so_conf: None,
    };
    let mut search = Search {
        input_context,
        line: dsos,
        target,
        candidate: PathBuf::new(),
        lib: if target.1 { "lib" } else { "lib64" },
        sysroot,
        probes: FxHashMap::default(),
        dirs: FxHashMap::default(),
        #[cfg(unix)]
        line_files: None,
    };
    // Look up each needed entry once per directory affecting the search
    // (including $ORIGIN and DT_RUNPATH), since --as-needed selection is known
    // only later; `closure` then walks only what GNU ld does.
    let speculative = dsos.iter().any(|dso| dso.as_needed);
    let mut out = NeededLibraries { speculative, ..NeededLibraries::default() };
    let mut line_found: Vec<Vec<Found>> = dsos.iter().map(|dso| Vec::with_capacity(dso.needed.len())).collect();
    let mut queue: VecDeque<(&'link [u8], By)> = (dsos.iter().enumerate())
        .filter(|(_, dso)| seed(dso))
        .flat_map(|(index, dso)| dso.needed.iter().map(move |&name| (name, By::Line(index))))
        .collect();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();
    let mut provider = line_providers(dsos, &retained);
    let mut seen = FxHashMap::default();
    seen.reserve(queue.len().min(1024));
    if queue.len() >= 32 {
        search.probes.reserve(queue.len().saturating_mul(12).min(2048));
        search.dirs.reserve(16);
    }
    let mut places = FxHashMap::default();
    let mut previous = None;
    let mut place = 0;
    let mut runpath = Vec::new();
    while let Some((name, by)) = queue.pop_front() {
        let parent = match by {
            By::Line(index) => dsos[index],
            By::Loaded(index) => &out.libraries[index],
        };
        let native_parent = input_context.native_sources().get(parent.source_identity(), &parent.name);
        let parent_path = match by {
            By::Line(_) => native_parent.as_deref().unwrap_or(Path::new(&parent.name)),
            By::Loaded(index) => &loaded_paths[index],
        };
        // The queue keeps each parent's entries together. For a
        // speculative search number equal (origin, runpath) pairs alike.
        if previous != Some(by) {
            previous = Some(by);
            runpath = parent.runpath.join(&b':');
            if speculative {
                let key = (parent_path.parent().unwrap_or(Path::new("")).to_owned(), runpath.clone());
                let next = places.len();
                place = *places.entry(key).or_insert(next);
            }
        }
        let probes = seen.len();
        let found = match seen.entry((name, place)) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(slot) => match provider(name, probes) {
                Some(Provider::Retained) => *slot.insert(Found::Line),
                source => {
                    let text = String::from_utf8_lossy(name);
                    if input_context.verbose() {
                        let _ = writeln!(std::io::stderr(), "bald: {text} needed by {}", parent.name);
                    }
                    // Search for the entry's bytes: a lossy spelling opens a decoy.
                    let native = bald_input_file_name::encode(name);
                    let file = bald_input_file_name::path(&native);
                    // GNU ld first tries the file of a line library that answers
                    // to the entry but was set aside (`--as-needed`): loaded again
                    // as a dependency, it binds weak references with no DT_NEEDED.
                    let set_aside = match source {
                        Some(Provider::SetAside(index)) => {
                            let dso = dsos[index];
                            let native = input_context.native_sources().get(dso.source_identity(), &dso.name);
                            Some(native.as_deref().map_or_else(|| PathBuf::from(&dso.name), Path::to_path_buf))
                        }
                        _ => None,
                    };
                    // It answers under the entry's name, as GNU ld's input does
                    // under its soname: the file may be a dev symlink (`libA.so`)
                    // that names neither the library nor what runs.
                    let hit = match set_aside {
                        Some(path) => search.try_in(par, Path::new(""), &path, true).map(|hit| match hit {
                            Hit::New(mut library, compatible, path) => {
                                library.soname = name.to_vec();
                                Hit::New(library, compatible, path)
                            }
                            hit @ Hit::Loaded(_) => hit,
                        }),
                        None => None,
                    };
                    let hit = match hit {
                        Some(hit) => Some(hit),
                        None => search.find(par, &mut locations, &file, parent_path, &runpath)?,
                    };
                    *slot.insert(match hit {
                        Some(Hit::Loaded(index)) => Found::Loaded(index),
                        Some(Hit::New(library, compatible, path)) => {
                            if input_context.verbose() {
                                let _ = writeln!(std::io::stderr(), "bald: found {text} at {}", library.name);
                            }
                            let index = out.libraries.len();
                            (search.probes).insert(path.clone(), Probe::Loaded(index, compatible));
                            queue.extend(library.needed.iter().map(|&next| (next, By::Loaded(index))));
                            out.loaded.push(Vec::with_capacity(library.needed.len()));
                            out.libraries.push(*library);
                            loaded_paths.push(path);
                            Found::Loaded(index)
                        }
                        None => Found::Missing,
                    })
                }
            },
        };
        match by {
            By::Line(index) => line_found[index].push(found),
            By::Loaded(index) => out.loaded[index].push(found),
        }
    }
    for (dso, found) in dsos.iter().zip(line_found) {
        out.line.insert(dso.name.clone(), found);
    }
    Ok(out)
}
impl<'link> Search<'_, 'link> {
    /// GNU ld's search for one entry: twice, the first time passing over a
    /// library that looks built against other versions of the libraries on
    /// the line.
    fn find(
        &mut self,
        par: &bald_par::Par,
        locations: &mut Locations,
        name: &Path,
        by: &Path,
        runpath: &[u8],
    ) -> Result<Option<Hit<'link>>> {
        let paths = bald_elf_needed_paths::native_list(runpath, &self.sysroot)?;
        for force in [false, true] {
            for list in [&locations.rpath_link, &locations.rpath, &locations.environment, &paths] {
                if let Some(found) = self.search_list(par, list, name, by, force)? {
                    return Ok(Some(found));
                }
            }
            if locations.ld_so_conf.is_none() {
                locations.ld_so_conf = Some(bald_elf_needed_paths::ld_so_conf(par, self.input_context, &self.sysroot)?);
            }
            for dir in locations.ld_so_conf.as_deref().unwrap_or_default() {
                if let Some(found) = self.search_dir(par, dir, name, by, force)? {
                    return Ok(Some(found));
                }
            }
            for dir in &locations.search_dirs {
                if let Some(found) = self.search_dir(par, dir, name, by, force)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }
    /// `ldelf_search_needed`: each directory of a colon-separated list, an
    /// empty one meaning the name as it is; an absolute name is tried as it
    /// is whatever the list.
    fn search_list(
        &mut self,
        par: &bald_par::Par,
        list: &[PathBuf],
        name: &Path,
        by: &Path,
        force: bool,
    ) -> Result<Option<Hit<'link>>> {
        if name.as_os_str().as_encoded_bytes().first() == Some(&b'/') {
            return Ok(self.try_in(par, Path::new(""), name, force));
        }
        if list.is_empty() {
            return Ok(None);
        }
        for dir in list {
            if let Some(found) = self.search_dir(par, dir, name, by, force)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }
    fn search_dir(
        &mut self,
        par: &bald_par::Par,
        dir: &Path,
        name: &Path,
        by: &Path,
        force: bool,
    ) -> Result<Option<Hit<'link>>> {
        let mut candidate = std::mem::take(&mut self.candidate);
        candidate.clear();
        candidate.as_mut_os_string().push(dir);
        candidate.push(name);
        let file = bald_elf_needed_paths::expand_native(
            candidate,
            || {
                let path =
                    if by.is_absolute() { by.to_owned() } else { std::env::current_dir().unwrap_or_default().join(by) };
                path.parent().unwrap_or(Path::new("")).to_owned()
            },
            self.lib,
        )?;
        let hit = self.try_in(par, file.parent().unwrap_or(Path::new("")), &file, force);
        self.candidate = file;
        Ok(hit)
    }
    /// `ldelf_try_needed`: a shared library for the output's target, which
    /// the first pass takes only if `compatible`.
    fn try_in(&mut self, par: &bald_par::Par, dir: &Path, file: &Path, force: bool) -> Option<Hit<'link>> {
        // A hit stays in the table across the two passes. Only a
        // deferred library changes hands when the second pass takes it.
        match self.probes.get(file) {
            Some(Probe::Loaded(index, compatible)) => return (force || *compatible).then_some(Hit::Loaded(*index)),
            Some(Probe::Deferred(_)) if force => {
                let Some(Probe::Deferred(library)) = self.probes.remove(file) else { unreachable!() };
                return Some(Hit::New(self.accept(library, file), false, file.to_owned()));
            }
            Some(Probe::Unusable | Probe::Deferred(_)) => return None,
            None => {}
        }
        let excluded = match self.dirs.get_mut(dir) {
            Some(Directory::Missing) => return None,
            Some(search) => search.excludes(dir, file),
            None => false,
        };
        let context = self.input_context;
        bald_elf_needed_paths::note_native(context, file);
        // A GNU input remap applies to a linker statement. A shared
        // object's DT_NEEDED search already has a candidate filename.
        let data = if excluded {
            None
        } else {
            bald_input_load::mmap_resolved_input(par, context, file, (true, None), true, 0).ok().map(|(bytes, _)| bytes)
        };
        let Some(data) = data else {
            // A library that appears here later changes what the link reads.
            bald_input_cache_state::note_miss(context.cache_recorder(), file);
            if !dir.as_os_str().is_empty() && !self.dirs.contains_key(dir) {
                let search = if !context.resolve(dir).is_dir() {
                    bald_input_cache_state::note_miss(context.cache_recorder(), dir);
                    Directory::Missing
                } else if cfg!(unix) && context.host_resolved_paths() {
                    // A host listing cannot answer for a preopened or rooted input.
                    Directory::Probing(1)
                } else {
                    Directory::Direct
                };
                self.dirs.insert(dir.to_owned(), search);
            }
            self.probes.insert(file.to_owned(), Probe::Unusable);
            return None;
        };
        // Another target's library is unusable whether or not it parses;
        // its header says so without transcoding or reading its tables.
        if let [0x7f, b'E', b'L', b'F', class, order, ..] = *data
            && let Some(&machine) = data.get(18..20).and_then(|bytes| <&[u8; 2]>::try_from(bytes).ok())
        {
            let big_endian = order == bald_elf_types::ELFDATA2MSB;
            let machine = if big_endian { u16::from_be_bytes(machine) } else { u16::from_le_bytes(machine) };
            if (machine, class == bald_elf_types::ELFCLASS32, big_endian) != self.target {
                return self.unusable(file);
            }
        }
        let data = if bald_input_elf32::needs_transcoding(data) {
            match bald_input_elf32::transcode(par, context.storage(), &file.to_string_lossy(), data) {
                Ok(data) => data,
                Err(_) => return self.unusable(file),
            }
        } else {
            data
        };
        let label = file.to_string_lossy();
        let basename = file.file_name().unwrap_or_default().to_string_lossy();
        let (parsed, fresh) = match self.line_copy(file) {
            Some(library) => (Ok(library), false),
            None => (
                {
                    SharedObject::parse_with_policy(
                        par,
                        context.storage(),
                        label.into_owned(),
                        basename.as_bytes(),
                        data,
                        false,
                        false,
                    )
                },
                true,
            ),
        };
        let Ok(mut library) = parsed else {
            return self.unusable(file);
        };
        if fresh {
            context.wrap_shared_references(&mut library);
        }
        if (library.e_machine, library.elf32, library.big_endian) != self.target {
            return self.unusable(file);
        }
        if file.to_str().is_none() {
            context.native_sources().note(library.source_identity(), &library.name, file);
        }
        let compatible = self.compatible(&library);
        if !force && !compatible {
            self.probes.insert(file.to_owned(), Probe::Deferred(Box::new(library)));
            return None;
        }
        Some(Hit::New(self.accept(Box::new(library), file), compatible, file.to_owned()))
    }
    /// A library on the line found again through DT_NEEDED parses to the
    /// same tables: reuse them, with the fields its line position set reset
    /// to what a fresh read of the file gives. Its references are already
    /// wrapped.
    #[cfg(unix)]
    fn line_copy(&mut self, file: &Path) -> Option<SharedObject<'link>> {
        use std::os::unix::fs::MetadataExt;
        let context = self.input_context;
        if context.lld() {
            return None;
        }
        let identity = |path: &Path| std::fs::metadata(context.resolve(path)).ok().map(|m| (m.dev(), m.ino()));
        let target = identity(file)?;
        let line = self.line;
        let files = self.line_files.get_or_insert_with(|| {
            (line.iter())
                .map(|dso| {
                    let native = context.native_sources().get(dso.source_identity(), &dso.name);
                    identity(native.as_deref().unwrap_or(Path::new(&dso.name)))
                })
                .collect()
        });
        let index = files.iter().position(|&known| known == Some(target))?;
        let mut library = line[index].clone();
        library.name = file.to_string_lossy().into_owned();
        library.as_needed = false;
        library.copy_needed = false;
        library.copied_dependency = false;
        library.indirect = false;
        library.archive_mode = None;
        (library.rank, library.grouped) = (0, false);
        library.extraction_resolved = Default::default();
        Some(library)
    }
    #[cfg(not(unix))]
    fn line_copy(&mut self, _file: &Path) -> Option<SharedObject<'link>> {
        None
    }
    fn unusable(&mut self, file: &Path) -> Option<Hit<'link>> {
        self.probes.insert(file.to_owned(), Probe::Unusable);
        None
    }
    /// GNU ld names a library it loads for DT_NEEDED by the file it found.
    fn accept(&self, mut library: Box<SharedObject<'link>>, file: &Path) -> Box<SharedObject<'link>> {
        library.soname = file.file_name().unwrap_or_default().as_encoded_bytes().to_vec();
        library
    }
    /// `ldelf_vercheck` and its Linux rule: a library that needs
    /// `libfoo.so.N` while the line has another `libfoo.so.M`, or one that
    /// needs libraries but no libc, waits for the second pass.
    fn compatible(&self, library: &SharedObject<'_>) -> bool {
        if library.needed.is_empty() {
            return true;
        }
        if !library.needed.iter().any(|name| name.starts_with(b"libc.so")) {
            return false;
        }
        !library.needed.iter().any(|&name| {
            let Some(at) = (name.windows(4)).position(|window| window == b".so.") else {
                return false;
            };
            let prefix = &name[..at + 4];
            !name.contains(&b'/')
                && self.line.iter().any(|dso| {
                    let soname = dso.soname.as_slice();
                    let soname = soname.rsplit(|&byte| byte == b'/').next().unwrap_or(soname);
                    soname != name && soname.starts_with(prefix)
                })
        })
    }
}
/// Add weak-only indirect providers without producing direct dependencies.
pub fn bind_weak<'link>(
    par: &bald_par::Par,
    files: &[bald_input_types::FileRef<'link>],
    libraries: &[SharedObject<'link>],
    dsos: &mut Vec<SharedObject<'link>>,
    indices: &mut Vec<usize>,
) {
    if libraries.is_empty() && !dsos.iter().any(|library| library.copied_dependency) {
        return;
    }
    // Tiny provider tables can reject most names before hashing them.
    let libraries: Vec<_> = libraries
        .iter()
        .chain(dsos.iter().filter(|library| library.copied_dependency))
        .map(|library| {
            let bounds = if library.defs.len() <= 16 {
                library
                    .defs
                    .keys()
                    .map(|name| name.len())
                    .fold((usize::MAX, 0), |(min, max), len| (min.min(len), max.max(len)))
            } else {
                (0, usize::MAX)
            };
            (library, bounds)
        })
        .collect();
    let providers = weak_providers(par, files, &libraries);
    for provider in providers {
        indices.push(indices.iter().copied().max().unwrap_or(0).saturating_add(1));
        dsos.push(provider);
    }
}

/// The weak-only providers among `libraries`, each keeping only the
/// definitions that some file references weakly and none strongly.
fn weak_providers<'link>(
    par: &bald_par::Par,
    files: &[bald_input_types::FileRef<'link>],
    libraries: &[(&SharedObject<'link>, (usize, usize))],
) -> Vec<SharedObject<'link>> {
    // Membership only: the set's order never reaches the output.
    let mut weak: rustc_hash::FxHashSet<&[u8]> = par
        .iter(files)
        .flat_map_iter(|file| {
            let libraries = &libraries;
            file.symbols[file.first_global..].iter().enumerate().filter_map(move |(index, symbol)| {
                if !symbol.is_undef() || symbol.binding() != bald_elf_types::STB_WEAK {
                    return None;
                }
                let name = file
                    .gsym_meta
                    .get(index)
                    .and_then(|meta| file.strtab.get(symbol.st_name as usize..)?.get(..meta.len as usize))
                    .unwrap_or_else(|| file.sym_name(symbol));
                libraries
                    .iter()
                    .any(|&(library, (min, max))| (min..=max).contains(&name.len()) && library.defs.contains_key(name))
                    .then_some(name)
            })
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect();
    if weak.is_empty() {
        return Vec::new();
    }
    // Few names are weak: their lengths reject most strong references
    // before their names are measured or hashed.
    let longest = weak.iter().map(|name| name.len()).max().unwrap_or(0);
    let mut lengths = vec![false; longest + 1];
    for name in &weak {
        lengths[name.len()] = true;
    }
    let strong: Vec<&[u8]> = par
        .iter(files)
        .flat_map_iter(|file| {
            let (weak, lengths) = (&weak, &lengths);
            let metadata = (file.gsym_meta.len() == file.symbols.len() - file.first_global).then_some(file.gsym_meta);
            (file.symbols[file.first_global..].iter().enumerate())
                .filter(|(_, symbol)| symbol.is_undef() && symbol.binding() != bald_elf_types::STB_WEAK)
                .filter(move |&(index, _)| {
                    metadata.is_none_or(|meta| lengths.get(meta[index].len as usize).copied().unwrap_or(false))
                })
                .map(|(_, symbol)| file.sym_name(symbol))
                .filter(move |name| weak.contains(name))
        })
        .collect();
    for name in strong {
        weak.remove(name);
    }
    if weak.is_empty() {
        return Vec::new();
    }
    // As for the references, a definition's length rejects most names.
    let wanted = |name: &[u8]| lengths.get(name.len()).copied().unwrap_or(false) && weak.contains(name);
    par.iter(libraries)
        .map_par(|par, &(library, _)| {
            let defs: Vec<_> = if let Some(keys) = library.defs.key_slice() {
                // In an exact, unedited library the keys are in walk order.
                // Read the owning symbol only for a wanted key. A hash lookup
                // could miss a listed key in a stale table.
                par.iter(keys)
                    .enumerate()
                    .filter_map(|(at, &name)| {
                        wanted(name).then(|| {
                            let (_, index) = library.defs.key_at(at).expect("key in the same list");
                            let symbol = *library.defs.record(index).expect("symbol of a listed key");
                            (name, symbol)
                        })
                    })
                    .collect()
            } else {
                (library.defs.par_iter(par))
                    .filter(|(name, _)| wanted(name))
                    .map(|(&name, &symbol)| (name, symbol))
                    .collect()
            };
            let mut provider = library.with_defs(defs.into_iter().collect());
            provider.indirect = true;
            provider.as_needed = true;
            provider.copied_dependency = false;
            provider
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_complete_small_ascii_listing_can_rule_out_a_name() {
        let listed = |names: &[&str]| Directory::collect(names.iter().map(|name| Ok((*name).into())));
        let mut directory = Directory::Listed(listed(&["libX.so", "other"]).unwrap());
        let mut excludes = |name| directory.excludes(Path::new("lib"), Path::new(name));
        assert!(excludes("lib/liby.so"));
        assert!(!excludes("lib/libX.so"));
        assert!(!excludes("lib/libx.so"));
        assert!(!excludes("lib/libé.so"));
        assert!(!excludes("lib/.."));
        assert!(listed(&["libX.so", "libK.so"]).is_none());
        let interrupted = [Ok("other".into()), Err(std::io::ErrorKind::Interrupted.into())];
        assert!(Directory::collect(interrupted.into_iter()).is_none());
        let names = |n| Directory::collect((0..n).map(|i| Ok(format!("lib{i}.so").into())));
        assert!(names(256).is_some());
        assert!(names(257).is_none());
    }
}

#[cfg(test)]
mod provider_tests {
    use super::{Provider, first_retention, line_providers};
    use bald_dynamic::SharedObject;
    use bald_input_storage::LinkStorage;

    #[test]
    fn retained_spelling_wins_and_the_first_input_decides() {
        let storage = LinkStorage::new();
        let image = bald_test_support_elf_images::shared_image(0x12);
        bald_test_support_par::par(|par| {
            let input = SharedObject::parse(par, &storage, "base".into(), "base", &image, false).unwrap();
            let make = |name: &str, soname: &[u8]| {
                let mut dso = input.clone();
                dso.name = name.to_string();
                dso.soname = soname.to_vec();
                dso
            };
            let first = make("libA.so", b"libB.so");
            let second = make("libC.so", b"libA.so");
            let last = make("libD.so", b"libB.so");
            let raw = make("dev", b"\xff");
            let padding = make("other", b"other");
            for count in [4, 30, 31, 32, 64] {
                let mut line = vec![&first, &second, &last, &raw];
                line.resize(count, &padding);
                line.push(&first);
                let mut kept = vec![false; line.len()];
                kept[count] = true;
                kept[1] = true;
                let retained = first_retention(&line, &kept);
                assert!(!retained(&first));
                assert!(retained(&second));
                let mut lookup = line_providers(&line, &retained);
                for n in [0, 15, 16, 17, 100] {
                    assert_eq!(lookup(b"libA.so", n), Some(Provider::Retained));
                    assert_eq!(lookup(b"libC.so", n), Some(Provider::Retained));
                    assert_eq!(lookup(b"libB.so", n), Some(Provider::SetAside(0)));
                    assert_eq!(lookup(b"libD.so", n), Some(Provider::SetAside(2)));
                    assert_eq!(lookup(b"\xff", n), Some(Provider::SetAside(3)));
                    assert_eq!(lookup("\u{fffd}".as_bytes(), n), None);
                }
            }
        });
    }
}
