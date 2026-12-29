//! `-l` library search over `-L` directories.
//!
//! Large links name hundreds of libraries and hundreds of search directories;
//! probing every `lib<name>.so`/`lib<name>.a` candidate with `stat` made the
//! search a serial quadratic prefix of the link. A directory probed often
//! enough is listed once instead. A name absent from a listing cannot be
//! opened there, so only listed candidates are confirmed with the original
//! probe. Listing a large system directory costs about a millisecond, so
//! the few libraries of an ordinary link keep probing directly. Missing
//! directories answer from an empty listing. Repeated directories can
//! reuse the misses of an earlier visit in the same search.
//!
//! As in GNU ld, a found library built for another target is skipped and
//! the search goes on. Object probes read only ELF headers; library scripts
//! are scanned for target directives.

use anyhow::Result;
use bald_args_common::{Input, InputKind};
use bald_input_cache_state as cache;
use bald_input_load::InputContext;
use bald_input_selection::{Directory, ScriptPlace};
use bald_library_target::Found;
use bald_par::Once;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::convert::Infallible;
use std::ffi::{OsStr, OsString};
use std::io::Write as _;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Direct probes a directory answers before it is listed instead.
const LIST_AFTER_PROBES: usize = 64;

/// Confirm `path` exists, recording a miss for `--verbose` and the relink cache.
pub fn probe(input_context: &InputContext<'_>, path: PathBuf) -> Result<PathBuf, PathBuf> {
    // The found path stays logical; `--chroot` rebases only the lookup.
    if input_context.resolve(&path).metadata().is_ok_and(|metadata| input_context.lld() || !metadata.is_dir()) {
        Ok(path)
    } else {
        miss(input_context, path)
    }
}

fn miss(input_context: &InputContext<'_>, path: PathBuf) -> Result<PathBuf, PathBuf> {
    if input_context.verbose() {
        let _ = writeln!(std::io::stderr(), "bald: attempt to open {} failed", path.display());
    }
    cache::note_miss(input_context.cache_recorder(), &path);
    Err(path)
}

// Probe text without allocating or rereading ordinary INPUT/GROUP scripts.
// Retain a keyword's suffix so a directive can straddle any read boundary.
fn may_name_target(file: &mut std::fs::File, head: &[u8; 20]) -> Option<bool> {
    const KEYWORD: &[u8] = b"OUTPUT_FORMAT";
    let mut bytes = [0u8; 512];
    bytes[..head.len()].copy_from_slice(head);
    let mut size = head.len();
    loop {
        let text = &bytes[..size];
        if memchr::memchr2_iter(b'O', b'\\', text).any(|at| text[at] == b'\\' || text[at..].starts_with(KEYWORD)) {
            return Some(true);
        }
        let keep = size.min(KEYWORD.len() - 1);
        bytes.copy_within(size - keep..size, 0);
        let read = loop {
            match file.read(&mut bytes[keep..]) {
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                result => break result.ok()?,
            }
        };
        if read == 0 {
            return Some(false);
        }
        size = keep + read;
    }
}

/// The ELF class, byte order and machine an output is built for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Target([u8; 4]);

impl Target {
    /// The target an ELF object or shared object header names.
    pub fn of(header: &[u8]) -> Option<Self> {
        let header = header.first_chunk::<20>()?;
        let e_type = &header[16..18];
        let elf = header.starts_with(b"\x7fELF") && matches!(e_type, [1 | 3, 0] | [0, 1 | 3]);
        elf.then(|| Self([header[4], header[5], header[18], header[19]]))
    }

    fn of_arch(arch: bald_elf_types::Arch) -> Self {
        let machine = if arch.big_endian() { arch.e_machine().to_be_bytes() } else { arch.e_machine().to_le_bytes() };
        Self([if arch.is_32bit() { 1 } else { 2 }, if arch.big_endian() { 2 } else { 1 }, machine[0], machine[1]])
    }

    /// The names of its format that GNU ld accepts in a library script.
    fn formats<'a>(self, context: &'a InputContext<'_>) -> [&'a str; 2] {
        let usual = || self.arch().map_or("", bald_script_targets::canonical_format);
        let name = context.script_format.get().0.unwrap_or_else(usual);
        let alias = match name {
            "elf32-shl" => "elf32-sh-linux",
            "elf32-sh-linux" => "elf32-shl",
            "elf32-sh" => "elf32-shbig-linux",
            "elf32-shbig-linux" => "elf32-sh",
            name => name,
        };
        [name, alias]
    }

    /// Reuse the probed ELF identity without reopening an input.
    pub fn arch(self) -> Option<bald_elf_types::Arch> {
        let [class, endian, lo, hi] = self.0;
        let machine = match endian {
            1 => u16::from_le_bytes([lo, hi]),
            2 => u16::from_be_bytes([lo, hi]),
            _ => return None,
        };
        bald_elf_types::Arch::from_ident(machine, class == 1, endian == 2)
    }

    /// The target of the file at `path`: an object's, or an archive's
    /// first object member's (including thin archives), or a script's
    /// OUTPUT_FORMAT. Unknown formats and unreadable files have no identity.
    fn of_file(path: &Path) -> Option<Self> {
        Self::of_file_depth(path, 0, None, None, &mut Vec::new())
    }

    fn of_file_depth(
        path: &Path,
        depth: usize,
        big: Option<bool>,
        context: Option<&InputContext<'_>>,
        dependencies: &mut Vec<PathBuf>,
    ) -> Option<Self> {
        if depth > 8 {
            return None;
        }
        let physical = context.map_or(Cow::Borrowed(path), |context| context.resolve(path));
        // Opening a FIFO here would take its bytes from the input's own read.
        if !physical.is_file() {
            return None;
        }
        let file = std::fs::File::open(physical).ok()?;
        Self::of_open_file(path, file, depth, big, context, dependencies, None)
    }

    fn of_open_file(
        path: &Path,
        mut file: std::fs::File,
        depth: usize,
        big: Option<bool>,
        context: Option<&InputContext<'_>>,
        dependencies: &mut Vec<PathBuf>,
        head: Option<[u8; 20]>,
    ) -> Option<Self> {
        let mut head = match head {
            Some(head) => head,
            None => {
                let mut head = [0u8; 20];
                file.read_exact(&mut head).ok()?;
                head
            }
        };
        let thin = head.starts_with(bald_ar::THIN_MAGIC);
        if !thin && !head.starts_with(bald_ar::ARCHIVE_MAGIC) {
            if let Some(target) = Self::of(&head) {
                return Some(target);
            }
            // Only text inputs can carry OUTPUT_FORMAT. Binary and ordinary
            // object probes retain their bounded header read.
            if head.contains(&0) {
                return None;
            }
            if !may_name_target(&mut file, &head)? {
                return None;
            }
            file.seek(SeekFrom::Start(0)).ok()?;
            let mut text = String::new();
            file.read_to_string(&mut text).ok()?;
            let script = bald_script_parse::parse(&text).ok()?;
            let format = script.output_formats.first()?.format.selected_text(big).ok()?;
            return bald_script_targets::format_arch(format).map(Self::of_arch);
        }
        // Past the symbol and long-name tables, a few members at most.
        let mut offset = 8u64;
        let mut long_names = Vec::new();
        for _ in 0..4 {
            let mut header = [0u8; 60];
            file.seek(SeekFrom::Start(offset)).ok()?;
            file.read_exact(&mut header).ok()?;
            let member = bald_ar::Header::at(&header, 0).ok()?;
            let size = bald_ar::decimal_field(member.size_field())? as u64;
            let mut name = member.name_field().to_vec();
            // A BSD long name precedes the member's bytes.
            if let Some(len) = name.strip_prefix(b"#1/") {
                let len = bald_ar::decimal_field(len).filter(|&len| len <= 4096)?;
                let mut long = vec![0u8; len];
                file.read_exact(&mut long).ok()?;
                name = long;
            }
            let special = name.starts_with(b"/ ")
                || name.starts_with(b"// ")
                || name.starts_with(b"/SYM64/")
                || name.starts_with(b"/<ECSYMBOLS>/")
                || name.starts_with(b"__.SYMDEF");
            if thin && name.starts_with(b"// ") {
                if size > file.metadata().ok()?.len().saturating_sub(offset + 60) {
                    return None;
                }
                long_names.resize(usize::try_from(size).ok()?, 0);
                file.read_exact(&mut long_names).ok()?;
            }
            if !special && thin {
                let name = bald_ar::gnu_member_name(member.name_field(), &long_names)?;
                #[cfg(unix)]
                let name = <OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(name);
                #[cfg(not(unix))]
                let name = std::str::from_utf8(name).ok()?;
                let member = path.parent()?.join(name);
                dependencies.push(member.clone());
                return Self::of_file_depth(&member, depth + 1, big, context, dependencies);
            }
            if !special {
                file.read_exact(&mut head).ok()?;
                return Self::of(&head);
            }
            offset = bald_ar::next_member(offset as usize + 60, size as usize)? as u64;
        }
        None
    }
}

/// The `-L` directories of one link, each listed lazily and at most once.
pub struct LibrarySearch<'a> {
    dirs: Cow<'a, [PathBuf]>,
    /// How many of them come before the default directories.
    first: usize,
    defaults: Once<Option<Box<LibrarySearch<'static>>>>,
    target: Option<Target>,
    checks: Vec<Checks>,
    // A hit can settle another search on this same path. Still load and
    // expand the input at each position where it occurs.
    hits: FxHashMap<&'a str, [Once<PathBuf>; 2]>,
    /// This is another search's [`LibrarySearch::other_width`].
    widened: bool,
}

#[derive(Default)]
struct Checks {
    repeated: bool,
    listing: Once<Option<FxHashSet<OsString>>>,
    probes: AtomicUsize,
}

impl Checks {
    fn absent(&self, context: &InputContext<'_>, dir: &Path, file: &OsStr) -> bool {
        // An empty -L resolves relative to / or . instead. Exact names can
        // also contain paths that a listing of this directory cannot answer.
        let bytes = file.as_encoded_bytes();
        if dir.as_os_str().is_empty() || matches!(bytes, b"" | b"." | b"..") || bytes.contains(&b'/') {
            return false;
        }
        let missing =
            |listing: &Option<FxHashSet<OsString>>| listing.as_ref().is_some_and(|names| !names.contains(file));
        if let Some(listing) = self.listing.get() {
            return missing(listing);
        }
        let probes = self.probes.fetch_add(1, Ordering::Relaxed);
        if probes < LIST_AFTER_PROBES {
            // Search paths often name optional directories that do not
            // exist. One stat after the first few probes can settle every
            // remaining name, without listing a large directory early.
            #[cfg(unix)]
            if probes == 3
                && std::fs::metadata(context.resolve(dir)).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
            {
                let _ = self.listing.set(Some(FxHashSet::default()));
                return true;
            }
            return false;
        }
        missing(self.listing.get_or_init(|| {
            let entries = std::fs::read_dir(context.resolve(dir)).ok()?;
            // A partial listing cannot establish absence.
            entries.map(|entry| entry.ok().map(|entry| entry.file_name())).collect()
        }))
    }
}

/// Facts about one -l search, including probes from the default directories.
#[derive(Default)]
struct Misses {
    absent: Vec<PathBuf>,
    incompatible: bool,
}

impl<'a> LibrarySearch<'a> {
    pub fn new(dirs: &'a [PathBuf]) -> Self {
        Self::from_dirs(Cow::Borrowed(dirs))
    }
    /// One search path and target for this link's input expansion.
    /// Share a successful probe only for repeated `-l` spellings.
    pub fn for_inputs(dirs: &'a [PathBuf], context: &InputContext<'_>, inputs: &'a [Input<'_>]) -> Self {
        let mut search = Self::new(dirs).with_target(library_target(context, inputs));
        if !context.verbose() {
            use InputKind::{File, Framework, Lib, NativeFile, ScriptFile};
            search.note_repeats(inputs.iter().filter_map(|input| match &input.kind {
                Lib(name) => Some(name.as_str()),
                File(_) | NativeFile(_) | ScriptFile(_) | Framework(_) => None,
            }));
        }
        search
    }

    fn note_repeats(&mut self, names: impl Iterator<Item = &'a str>) {
        let mut seen = FxHashSet::default();
        for name in names {
            if !seen.insert(name) {
                self.hits.entry(name).or_default();
            }
        }
    }

    /// The same search, and then the directories of scripts. GNU ld searches them last.
    pub fn extended(&self, dirs: impl IntoIterator<Item = PathBuf>) -> LibrarySearch<'static> {
        let all = self.dirs.iter().cloned().chain(dirs).collect();
        LibrarySearch { first: self.first, ..LibrarySearch::from_dirs(Cow::Owned(all)).with_target(self.target) }
    }
    /// Whether the scripts of the input at this position added directories that this search
    /// does not have yet. Then return it with them.
    pub fn with_noted(
        &self,
        context: &InputContext<'_>,
        position: usize,
        known: &mut usize,
    ) -> Option<LibrarySearch<'static>> {
        let noted = context.script_search_dirs().into_iter().filter(|&(at, _)| at == position);
        let new: Vec<_> = noted.skip(*known).map(|(_, dir)| dir).collect();
        *known += new.len();
        (!new.is_empty()).then(|| self.extended(new))
    }
    /// Append a parser-discovered directory without invalidating earlier caches.
    pub fn push_dir(&mut self, dir: PathBuf) {
        self.dirs.to_mut().push(dir);
        self.checks.push(Checks::default());
        self.hits.clear();
    }
    fn from_dirs(dirs: Cow<'a, [PathBuf]>) -> Self {
        // The same exact spelling has the same candidates. Avoid building
        // a set on the short search paths of most links.
        let mut seen = FxHashSet::default();
        let checks = dirs
            .iter()
            .map(|dir| Checks { repeated: dirs.len() >= 16 && !seen.insert(dir.as_os_str()), ..Checks::default() })
            .collect();
        Self {
            hits: FxHashMap::default(),
            checks,
            first: dirs.len(),
            dirs,
            target: None,
            defaults: Once::new(),
            widened: false,
        }
    }
    fn defaults(&self, context: &InputContext<'_>) -> Option<&LibrarySearch<'static>> {
        let target = self.target;
        self.defaults
            .get_or_init(|| {
                let dirs = context.default_library_dirs(target.and_then(Target::arch));
                (!dirs.is_empty()).then(|| Box::new(LibrarySearch::from_dirs(Cow::Owned(dirs)).with_target(target)))
            })
            .as_deref()
    }
    /// Skip libraries built for anything but `target`.
    pub fn with_target(mut self, target: Option<Target>) -> Self {
        self.hits.clear();
        self.target = target;
        self
    }

    pub fn dirs(&self) -> &[PathBuf] {
        &self.dirs
    }

    /// Note a file for another target, as GNU ld reports it before it searches on.
    fn skip(
        &self,
        par: &bald_par::Par,
        input_context: &InputContext<'_>,
        path: &Path,
        searched: std::fmt::Arguments<'_>,
        dependencies: &[PathBuf],
    ) {
        if !input_context.quiet_search_mismatch() {
            let _ = writeln!(
                std::io::stderr(),
                "bald: skipping incompatible {} when searching for {searched}",
                path.display()
            );
        }
        // Replacing the archive or any external thin member can change its
        // target. Record only rejected probes; accepted inputs are loaded by
        // the ordinary path and keep their incremental fast path intact.
        if input_context.cache_recorder().captures_inputs() {
            cache::mark_cache_stale(input_context.cache_recorder());
            for dependency in std::iter::once(path).chain(dependencies.iter().map(PathBuf::as_path)) {
                if bald_input_load::mmap_input(par, input_context, dependency).is_err() {
                    cache::note_miss(input_context.cache_recorder(), dependency);
                }
            }
        } else if input_context.record_dependencies && !input_context.lld() {
            // GNU ld lists a candidate it opened and rejected too. The
            // cache path above already records it through mmap_input.
            input_context.dependency_ledger().record(path);
        }
    }

    fn probe_compatible_for(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        path: PathBuf,
        searched: std::fmt::Arguments<'_>,
        incompatible: &mut bool,
    ) -> Result<PathBuf, PathBuf> {
        let Some(target) = self.target.filter(|_| skips_incompatible(context)) else {
            return probe(context, path);
        };
        let physical = context.resolve(&path);
        // Opening a FIFO here would take its bytes from the library's own read.
        #[cfg(unix)]
        let opened = match std::fs::metadata(&physical) {
            Ok(file) if std::os::unix::fs::FileTypeExt::is_fifo(&file.file_type()) => return Ok(path),
            Ok(_) => std::fs::File::open(physical),
            Err(error) => Err(error),
        };
        #[cfg(not(unix))]
        let opened = std::fs::File::open(physical);
        let mut found = match opened {
            Ok(mut file) => {
                let mut head = [0; 20];
                match file.read_exact(&mut head) {
                    Ok(()) => Found::File(head, Probe { file, path: Cow::Borrowed(&path), context, beside: None }),
                    Err(error) if error.kind() == std::io::ErrorKind::IsADirectory => Found::Nothing,
                    Err(_) => Found::Unread,
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Found::Nothing,
            // Preserve the old existence/error policy for unreadable paths.
            Err(_) => {
                probe(context, path.clone())?;
                Found::Unread
            }
        };
        let mut dependencies = Vec::new();
        let taken = match found {
            Found::File(head, probe) if context.lld() => {
                let big = Some(target.0[1] == 2);
                Target::of_open_file(&path, probe.file, 0, big, Some(context), &mut dependencies, Some(head))
                    .is_none_or(|other| other == target)
            }
            Found::Nothing | Found::Unread | Found::File(..) => {
                let [name, alias] = target.formats(context).map(str::as_bytes);
                let taken = bald_library_target::takes(target.0, name, alias, &mut found);
                match found {
                    Found::Nothing => return miss(context, path),
                    Found::Unread => {}
                    Found::File(_, probe) => dependencies.extend(probe.beside),
                }
                taken
            }
        };
        if !taken {
            *incompatible = true;
            self.skip(par, context, &path, searched, &dependencies);
            return Err(path);
        }
        Ok(path)
    }

    /// Probe `dirs[index]/file`, skipping the stat when the directory listing
    /// proves the name absent. Unlistable directories are probed directly.
    fn candidate(
        &self,
        par: &bald_par::Par,
        input_context: &InputContext<'_>,
        index: usize,
        file: &OsStr,
        name: &str,
        misses: &mut Misses,
    ) -> Option<PathBuf> {
        // A hit would have ended this search. The earlier visits already
        // recorded the missing files. Keep every attempt for --verbose and
        // every warning about an incompatible library.
        let checks = &self.checks[index];
        if checks.repeated && !input_context.verbose() && !misses.incompatible {
            return None;
        }
        let dir = &self.dirs[index];
        // An empty -L argument is the root directory for BFD and the current directory for LLD.
        let path = || {
            if input_context.lld() {
                bald_input_selection::elf_candidate_path(dir, file)
            } else {
                gnu_candidate_path(dir, file)
            }
        };
        if checks.absent(input_context, dir, file) {
            if input_context.verbose() {
                let _ = writeln!(std::io::stderr(), "bald: attempt to open {} failed", path().display());
            }
            if input_context.cache_recorder().captures_inputs() {
                misses.absent.push(path());
            }
            return None;
        }
        self.probe_compatible_for(par, input_context, path(), format_args!("-l{name}"), &mut misses.incompatible).ok()
    }

    /// Every directory to search in order.
    fn places<'s>(&'s self, context: &'s InputContext<'_>) -> impl Iterator<Item = (&'s LibrarySearch<'s>, usize)> {
        let defaults = move || self.defaults(context);
        (0..).map_while(move |index| {
            let usual = || defaults().map_or(0, |search| search.dirs.len());
            match bald_input_selection::directory(index, self.first, self.dirs.len(), usual)? {
                Directory::Given(at) => Some((self, at)),
                Directory::Usual(at) => defaults().map(|search| (search, at)),
            }
        })
    }

    /// Resolve `-l<name>` in GNU order: per directory, `lib<name>.so` then
    /// `lib<name>.a` (only the archive under `-static`); `-l:file` searches
    /// for the literal file name.
    pub fn find(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        name: &str,
        static_mode: bool,
    ) -> Result<PathBuf> {
        let shared =
            if context.verbose() { None } else { self.hits.get(name).map(|paths| &paths[usize::from(static_mode)]) };
        if let Some(hit) = shared.and_then(|slot| slot.get()) {
            return Ok(hit.clone());
        }
        // Names a directory's listing proves absent are noted together
        // once the search ends.
        let mut misses = Misses::default();
        let found =
            bald_input_selection::find(self.places(context), name, static_mode, |(search, index), file: &str| {
                search.candidate(par, context, index, OsStr::new(file), name, &mut misses)
            });
        cache::note_misses(context.cache_recorder(), &misses.absent);
        // Preserve every incompatible candidate warning and wider-target search.
        if !misses.incompatible
            && let (Some(slot), Some(hit)) = (shared, &found)
        {
            // Parallel searches can both reach the same file. Each
            // has already recorded its misses and can use its own hit.
            let _ = slot.set(hit.clone());
        }
        let found = found.or_else(|| self.other_width(context)?.find(par, context, name, static_mode).ok());
        found.ok_or_else(|| missing_library(context, name, static_mode))
    }

    /// GNU ld takes an RV64 library in an RV32 link, and refuses only a
    /// member it needs: U-Boot names libgcc in links that need nothing of it.
    /// One of the right width goes first here, wherever it is.
    #[cold]
    fn other_width(&self, context: &InputContext<'_>) -> Option<LibrarySearch<'static>> {
        let mut target = self.target.filter(|target| target.arch().is_some_and(bald_elf_types::Arch::is_riscv))?;
        if context.lld() || self.widened {
            return None;
        }
        target.0[0] ^= 3;
        let search = LibrarySearch::from_dirs(Cow::Owned(self.dirs.to_vec())).with_target(Some(target));
        let _ = search.defaults.set(None);
        Some(LibrarySearch { widened: true, ..search })
    }

    pub fn find_native(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        name: &OsStr,
        static_mode: bool,
    ) -> Result<PathBuf> {
        if let Some(name) = name.to_str() {
            return self.find(par, context, name, static_mode);
        }
        let display_name = name.to_string_lossy();
        let mut misses = Misses::default();
        let found =
            bald_input_selection::find_native(self.places(context), name, static_mode, |(search, index), file| {
                search.candidate(par, context, index, file, &display_name, &mut misses)
            });
        cache::note_misses(context.cache_recorder(), &misses.absent);
        found.ok_or_else(|| missing_library(context, &display_name, static_mode))
    }
}

/// An open file, as the choice of a library reads it.
struct Probe<'a, 'c> {
    file: std::fs::File,
    path: Cow<'a, Path>,
    context: &'a InputContext<'c>,
    /// The file with the first member of a thin archive.
    beside: Option<PathBuf>,
}

impl Probe<'_, '_> {
    fn array<const N: usize>(&mut self, at: usize) -> Option<[u8; N]> {
        let mut bytes = [0; N];
        self.file.seek(SeekFrom::Start(at as u64)).ok()?;
        self.file.read_exact(&mut bytes).ok()?;
        Some(bytes)
    }
}

impl bald_library_target::Library for Probe<'_, '_> {
    fn head(&mut self, at: usize) -> Option<[u8; 20]> {
        self.array(at)
    }

    fn header(&mut self, at: usize) -> Option<[u8; 60]> {
        self.array(at)
    }

    fn bytes(&mut self, at: usize, size: usize) -> Option<Vec<u8>> {
        // A broken size must not ask for more memory than the file has.
        if size as u64 > self.file.metadata().ok()?.len().checked_sub(at as u64)? {
            return None;
        }
        let mut bytes = vec![0; size];
        self.file.seek(SeekFrom::Start(at as u64)).ok()?;
        self.file.read_exact(&mut bytes).ok()?;
        Some(bytes)
    }

    fn text(&mut self) -> Option<Vec<u8>> {
        let mut text = Vec::new();
        self.file.seek(SeekFrom::Start(0)).ok()?;
        self.file.read_to_end(&mut text).ok()?;
        Some(text)
    }

    fn beside(&mut self, name: &[u8]) -> Option<Self> {
        #[cfg(unix)]
        let name = <OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(name);
        #[cfg(not(unix))]
        let name = std::str::from_utf8(name).ok()?;
        let path = self.path.parent()?.join(name);
        self.beside = Some(path.clone());
        let file = std::fs::File::open(self.context.resolve(&path)).ok()?;
        Some(Self { file, path: Cow::Owned(path), context: self.context, beside: None })
    }
}

impl LibrarySearch<'_> {
    /// The directories in the order of the search, also for the names in scripts.
    pub fn all_dirs<'s>(&'s self, context: &'s InputContext<'_>) -> impl Iterator<Item = &'s PathBuf> {
        self.places(context).map(|(search, index)| &search.dirs[index])
    }

    /// The file of an INCLUDE. `added` are the directories that the scripts before it name.
    pub fn find_included(&self, context: &InputContext<'_>, name: &Path, added: &[PathBuf]) -> Option<PathBuf> {
        let added = added.iter().map(|dir| Cow::Owned(context.expand_search_dir(dir)));
        let dirs = self.all_dirs(context).map(Cow::Borrowed).chain(added);
        bald_input_selection::find_from_here(name, dirs, |place: ScriptPlace<Infallible, _, Cow<'_, PathBuf>>| {
            let candidate = match place {
                ScriptPlace::Near(never) => match never {},
                ScriptPlace::Here(name) => name.to_path_buf(),
                // Both linkers also look below the directories for a missing absolute name.
                ScriptPlace::Below(dir) if context.lld() => {
                    bald_input_selection::elf_candidate_path(&dir, name.as_os_str())
                }
                ScriptPlace::Below(dir) => gnu_candidate_path(&dir, name.as_os_str()),
            };
            probe(context, candidate).ok()
        })
    }

    /// Probe a candidate for a script's `INPUT`/`GROUP` name: GNU ld skips
    /// one built for another target and searches on, as for `-l`.
    pub fn probe_script_input(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        path: PathBuf,
        name: &Path,
    ) -> Result<PathBuf, PathBuf> {
        if context.lld() {
            return probe(context, path);
        }
        self.probe_compatible_for(par, context, path, format_args!("{}", name.display()), &mut false)
    }

    /// Resolve a relative script input, returning whether we reached
    /// the library directories. Leave a failed search at the direct
    /// path for the caller's normal missing-input diagnostic.
    #[inline(always)]
    pub fn search_script_input(
        &self,
        par: &bald_par::Par,
        context: &InputContext<'_>,
        name: &Path,
        local: PathBuf,
        direct: PathBuf,
    ) -> (PathBuf, bool) {
        let mut searched = false;
        let found = bald_input_selection::find_script_input(local, &direct, self.all_dirs(context), |place| {
            searched = matches!(place, ScriptPlace::Below(_));
            let candidate = match place {
                ScriptPlace::Near(local) => local,
                ScriptPlace::Here(direct) => direct.clone(),
                ScriptPlace::Below(dir) if context.lld() => dir.join(name),
                ScriptPlace::Below(dir) => gnu_candidate_path(dir, name.as_os_str()),
            };
            self.probe_script_input(par, context, candidate, name).ok()
        });
        match found {
            Some(path) => (path, searched),
            None => (direct, true),
        }
    }
}

/// GNU ld skips a found library built for another target. ld.lld does so
/// too once `-m` names the target (LLD #102490: it refused a host script
/// whose OUTPUT_FORMAT named another target), but otherwise lets the link
/// report the mismatch.
fn skips_incompatible(input_context: &InputContext<'_>) -> bool {
    !input_context.lld() || input_context.library_emulation().is_some()
}

/// An absent `-l` library, in each reference's words: a missing file, not
/// a malformed input.
fn missing_library(input_context: &InputContext<'_>, name: &str, static_mode: bool) -> anyhow::Error {
    let text = if input_context.lld() {
        format!("unable to find library -l{name}")
    } else if static_mode {
        format!(
            "cannot find -l{name}: No such file or directory\nhave you installed the static version of the {name} library ?"
        )
    } else {
        format!("cannot find -l{name}: No such file or directory")
    };
    bald_error::message(bald_error_core::ErrorKind::Environment, text).into()
}

/// The target `-l` libraries (and, for GNU, files a script's `INPUT` or
/// `GROUP` searches for) must suit: the first directly named ELF file's
/// (including archive members), or else the default one's, unless `-m` (or, for GNU, a script's
/// OUTPUT_FORMAT) names an explicit target.
pub fn library_target(input_context: &InputContext<'_>, inputs: &[Input<'_>]) -> Option<Target> {
    if input_context.lld() && !inputs.iter().any(|input| matches!(input.kind, InputKind::Lib(_))) {
        return None;
    }
    let script_arch = || input_context.script_format.get().0.and_then(bald_script_targets::format_arch);
    if let Some(arch) = input_context.library_emulation().or_else(|| (!input_context.lld()).then(script_arch).flatten())
    {
        return Some(Target::of_arch(arch));
    }
    let named = inputs.iter().enumerate().find_map(|(position, input)| {
        let path = match &input.kind {
            InputKind::File(path) => Path::new(&**path),
            InputKind::NativeFile(path) => path,
            InputKind::ScriptFile(file) if !file.producer => file.path.as_path(),
            InputKind::ScriptFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => return None,
        };
        let mapped = input_context.remap_path_at(path, position);
        Target::of_file(&input_context.resolve(&mapped))
    });
    // Like GNU ld, a link that names no object is for the default emulation.
    named.or_else(|| (!input_context.lld()).then(|| Target::of_arch(bald_args_gnu_defaults::host())))
}

/// A searched GNU input script must name the current target in every format
/// declaration. Top-level positional files retain their separate no-op policy.
pub fn check_input_format(
    script: &bald_script_types::Script,
    context: &bald_input_load::InputContext<'_>,
    inputs: &[bald_args_common::Input<'_>],
    inferred: &bald_par::Once<String>,
) -> Result<()> {
    if context.lld() || script.output_formats.is_empty() {
        return Ok(());
    }
    let (explicit, big) = context.script_format.get();
    let target = explicit.unwrap_or_else(|| inferred.get_or_init(|| infer_format(context, inputs)));
    for event in &script.output_formats {
        let name = event.format.selected_text(big).map_err(|error| error.into_anyhow())?;
        anyhow::ensure!(
            bald_script_targets::input_formats_equivalent(name, target),
            "OUTPUT_FORMAT {name:?} is incompatible with input target {target:?}"
        );
    }
    Ok(())
}

#[cold]
fn infer_format(context: &bald_input_load::InputContext<'_>, inputs: &[bald_args_common::Input<'_>]) -> String {
    use bald_args_common::InputKind;
    use std::io::Read;
    let arch = inputs
        .iter()
        .find_map(|input| {
            let path = match &input.kind {
                InputKind::File(path) => std::path::Path::new(&**path),
                InputKind::NativeFile(path) => path,
                InputKind::ScriptFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => {
                    return None;
                }
            };
            let mut head = [0u8; 20];
            let physical = context.resolve(path);
            // Opening a FIFO here would take its bytes from the input's own read.
            physical.is_file().then(|| std::fs::File::open(physical).ok()).flatten()?.read_exact(&mut head).ok()?;
            if !head.starts_with(b"\x7fELF") {
                return None;
            }
            let big = head[5] == 2;
            let machine =
                if big { u16::from_be_bytes([head[18], head[19]]) } else { u16::from_le_bytes([head[18], head[19]]) };
            bald_elf_types::Arch::from_ident(machine, head[4] == 1, big)
        })
        .unwrap_or(bald_elf_types::Arch::X86_64);
    bald_script_targets::canonical_format(arch).to_owned()
}

/// GNU ld concatenates the search directory, `/` and the name, so `-L dir/`
/// finds `dir//libfoo.a`: that spelling shows in `-t`, diagnostics and a
/// `-b binary` input's symbol names. LLD appends a path component.
pub fn gnu_candidate_path(dir: &Path, file: &OsStr) -> PathBuf {
    let mut path = dir.as_os_str().to_owned();
    path.push("/");
    path.push(file);
    PathBuf::from(path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_input_storage::LinkStorage;

    #[test]
    fn configured_defaults_stay_lazy_until_explicit_paths_are_exhausted() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("liblocal.a"), b"!<arch>\n").unwrap();
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, cache::CacheRecorder::disabled(), false, false, None)
            .with_default_library_dirs(true, Some(bald_elf_types::Arch::X86_64));
        let dirs = [directory.path().to_path_buf()];
        let search = LibrarySearch::new(&dirs);
        assert!(bald_test_support_par::par(|par| search.find(par, &context, "local", true)).is_ok());
        assert!(search.defaults.get().is_none());
        assert_eq!(search.all_dirs(&context).next(), Some(&dirs[0]));
        assert!(search.defaults.get().is_none());
        assert!(search.all_dirs(&context).count() > 1);
        assert!(search.defaults.get().is_some());
    }

    #[test]
    fn searched_script_and_thin_member_have_target_identity() {
        let root = tempfile::tempdir().unwrap();
        let mut object = [0u8; 20];
        object[..6].copy_from_slice(b"\x7fELF\x01\x01");
        object[16] = 1;
        object[18] = 3;
        let expected = Target::of(&object).unwrap();
        std::fs::write(root.path().join("member.o"), object).unwrap();
        std::fs::write(root.path().join("script.so"), b"OUTPUT_FORMAT(elf32-i386)\nGROUP(member.o)").unwrap();
        assert_eq!(Target::of_file(&root.path().join("script.so")), Some(expected));
        let mut thin = b"!<thin>\n".to_vec();
        thin.extend_from_slice(
            format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "member.o/", 0, 0, 0, 644, 20).as_bytes(),
        );
        std::fs::write(root.path().join("thin.a"), thin).unwrap();
        assert_eq!(Target::of_file(&root.path().join("thin.a")), Some(expected));
        let mut malformed = b"!<thin>\n".to_vec();
        malformed.extend_from_slice(
            format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "//", 0, 0, 0, 644, 9_999_999_999u64).as_bytes(),
        );
        std::fs::write(root.path().join("broken.a"), malformed).unwrap();
        assert_eq!(Target::of_file(&root.path().join("broken.a")), None);
    }

    #[test]
    fn script_targets_after_large_preambles_are_not_skipped() {
        let root = tempfile::tempdir().unwrap();
        let script = root.path().join("script.so");
        for padding in [0, 17, 491, 507, 4091, 8193] {
            let text = format!("/*{}*/ OUTPUT_FORMAT(elf32-i386)\nGROUP(member.o)", " ".repeat(padding));
            std::fs::write(&script, text).unwrap();
            assert_eq!(Target::of_file(&script).unwrap().arch(), Some(bald_elf_types::Arch::X86));
        }
        std::fs::write(&script, format!("/*{}*/ INPUT(member.o)", " ".repeat(8193))).unwrap();
        assert_eq!(Target::of_file(&script), None);
    }

    #[test]
    fn repeat_hits_are_local_to_the_search_and_static_mode() {
        let root = tempfile::tempdir().unwrap();
        let dirs = [root.path().to_owned()];
        let shared = dirs[0].join("libfoo.so");
        let archive = dirs[0].join("libfoo.a");
        std::fs::write(&shared, []).unwrap();
        std::fs::write(&archive, []).unwrap();
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, cache::CacheRecorder::disabled(), false, false, None);
        let mut search = LibrarySearch::new(&dirs);
        search.note_repeats(["foo", "bar", "foo"].into_iter());
        assert_eq!(search.hits.len(), 1);
        let find = |search: &LibrarySearch<'_>, mode| {
            bald_test_support_par::par(|par| search.find(par, &context, "foo", mode)).unwrap()
        };
        let count = |search: &LibrarySearch<'_>| search.checks[0].probes.load(Ordering::Relaxed);
        for _ in 0..3 {
            assert_eq!(find(&search, false), shared);
            assert_eq!(find(&search, true), archive);
            assert_eq!(count(&search), 2);
        }
        let extended = search.extended([dirs[0].clone()]);
        for _ in 0..=LIST_AFTER_PROBES {
            assert_eq!(find(&extended, false), shared);
        }
        assert!(extended.checks[0].listing.get().is_some());
        search.push_dir(dirs[0].clone());
        assert!(search.hits.is_empty());
    }

    #[test]
    fn search_misses_keep_the_first_path_and_repeat_observable_probes() {
        let root = tempfile::tempdir().unwrap();
        let first = root.path().join("first");
        let last = root.path().join("last");
        std::fs::create_dir(&first).unwrap();
        std::fs::create_dir(&last).unwrap();
        let missing = root.path().join("absent");
        let mut dirs = vec![missing.clone(); 16];
        dirs.push(first.clone());
        dirs.push(missing);
        dirs.push(first.clone());
        dirs.push(last.clone());
        std::fs::write(first.join("libfoo.so"), b"OUTPUT_FORMAT(elf32-i386)\nGROUP(x.o)").unwrap();
        std::fs::write(last.join("libfoo.a"), b"!<arch>\n").unwrap();
        std::fs::write(last.join("libbar.a"), b"!<arch>\n").unwrap();
        let storage = LinkStorage::new();
        for verbose in [false, true] {
            let context = InputContext::new(&storage, cache::CacheRecorder::disabled(), false, verbose, None);
            let mut search = LibrarySearch::new(&dirs).with_target(Some(Target([2, 1, 62, 0])));
            search.note_repeats(["bar", "foo", "bar", "foo"].into_iter());
            let find = |name| bald_test_support_par::par(|par| search.find(par, &context, name, false)).unwrap();
            assert_eq!(find("bar"), last.join("libbar.a"));
            let count = || search.checks[18].probes.load(Ordering::Relaxed);
            assert_eq!(count(), if verbose { 2 } else { 0 });
            assert_eq!(find("bar"), last.join("libbar.a"));
            assert_eq!(count(), if verbose { 4 } else { 0 });
            // A second incompatible candidate gets its warning too.
            let before = count();
            assert_eq!(find("foo"), last.join("libfoo.a"));
            assert_eq!(count(), before + 2);
            assert_eq!(find("foo"), last.join("libfoo.a"));
            assert_eq!(count(), before + 4);
            // This search starts afresh and can skip the repeat again.
            let before = count();
            assert_eq!(find(":libbar.a"), last.join("libbar.a"));
            assert_eq!(count(), before + usize::from(verbose));
            assert_eq!(search.all_dirs(&context).collect::<Vec<_>>(), dirs.iter().collect::<Vec<_>>());
        }
    }

    #[test]
    #[cfg(unix)]
    fn missing_directories_give_no_answers_for_paths_or_later_links() {
        let root = tempfile::tempdir().unwrap();
        let dirs = [root.path().join("optional")];
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, cache::CacheRecorder::disabled(), false, false, None);
        let search = LibrarySearch::new(&dirs);
        let checks = &search.checks[0];
        for _ in 0..8 {
            let _ = checks.absent(&context, &dirs[0], OsStr::new("libmissing.so"));
        }
        assert!(checks.absent(&context, &dirs[0], OsStr::new("libnew.so")));
        assert!(!checks.absent(&context, &dirs[0], OsStr::new("sub/libnew.so")));
        assert!(!checks.absent(&context, &dirs[0], OsStr::new("..")));

        std::fs::create_dir(&dirs[0]).unwrap();
        let new = dirs[0].join("libnew.so");
        std::fs::write(&new, []).unwrap();
        let again = LibrarySearch::new(&dirs);
        assert_eq!(bald_test_support_par::par(|par| again.find(par, &context, "new", false)).unwrap(), new);
    }
}
