use anyhow::Result;
use bald_args_common::CommonArgs;
use bald_args_macho::MachoArgs;
use bald_macho_input as macho_input;
use bald_macho_library_search::Places;
use bald_macho_object_checks::linkage::{Names, search};
use bald_macho_types::Nlist64;
use std::borrow::Cow;
use std::convert::Infallible;
use std::path::PathBuf;

/// A name with its hash, which selection reads for each table that it asks.
pub type ArchiveName<'a> = macho_input::SymbolName<'a>;

/// What a member defines and refers to by external names.
pub struct MemberNames<'a> {
    pub defined: Cow<'a, [ArchiveName<'a>]>,
    pub undefined: Cow<'a, [ArchiveName<'a>]>,
}

/// A parsed member's external definitions and references in the order of its
/// symbols, as `scan_archive_symbols` finds them. Extraction loads members in
/// the order of the references.
pub fn macho_archive_symbols<'a>(
    o: &'a macho_input::MachoObject<'_>,
) -> bald_archive_providers::Symbols<ArchiveName<'a>> {
    let mut names = FileNames { object: o, symbols: Default::default() };
    let Ok(()) = search(o.symbols.iter().copied().map(Ok::<_, Infallible>), &mut names);
    names.symbols
}

struct FileNames<'a, 'o> {
    object: &'a macho_input::MachoObject<'o>,
    symbols: bald_archive_providers::Symbols<ArchiveName<'a>>,
}

impl Names<Infallible> for FileNames<'_, '_> {
    // The object finds the hash of a name by the place of its symbol, so a
    // copy won't do.
    #[inline]
    fn define(&mut self, row: usize, _: &Nlist64) {
        if !self.object.is_lto_weak_loser(row) {
            self.symbols.defined.push(self.object.sym_name_hashed(&self.object.symbols[row]));
        }
    }
    #[inline]
    fn want(&mut self, row: usize, _: &Nlist64) {
        self.symbols.undefined.push(self.object.sym_name_hashed(&self.object.symbols[row]));
    }
    #[inline]
    fn want_target(&mut self, _: usize, symbol: &Nlist64) -> Result<(), Infallible> {
        self.symbols.undefined.push(ArchiveName::new(self.object.indirect_target(symbol)));
        Ok(())
    }
}

pub enum ArchiveMember<'link> {
    Lazy { name: String, data: &'link [u8], symbols: bald_macho_archive_scan::ArchiveSymbols<'link> },
    Parsed(macho_input::MachoObject<'link>),
}

#[derive(Clone)]
enum DefinedNames<L, P> {
    Lazy(L),
    Parsed { names: P, started: bool },
}
impl<L: Iterator, P: Iterator<Item = L::Item>> Iterator for DefinedNames<L, P> {
    type Item = L::Item;
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Lazy(names) => names.next(),
            Self::Parsed { names, started } => {
                *started = true;
                names.next()
            }
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Lazy(names) => names.size_hint(),
            Self::Parsed { names, started } => {
                if *started {
                    names.size_hint()
                } else {
                    // Unbounded until opened.
                    (0, None)
                }
            }
        }
    }
    fn count(self) -> usize {
        match self {
            Self::Lazy(names) => names.count(),
            Self::Parsed { names, .. } => names.count(),
        }
    }
    fn fold<B, F: FnMut(B, Self::Item) -> B>(self, init: B, f: F) -> B {
        match self {
            Self::Lazy(names) => names.fold(init, f),
            Self::Parsed { names, .. } => names.fold(init, f),
        }
    }
}

impl<'link> ArchiveMember<'link> {
    pub fn scan(name: String, data: &'link [u8]) -> Result<Self> {
        match bald_macho_archive_scan::scan_archive_symbols(&name, data).map_err(bald_error_core::Error::into_anyhow)? {
            Some(symbols) => Ok(Self::Lazy { name, data, symbols }),
            None => {
                Ok(Self::Parsed(macho_input::parse_bytes(name, data).map_err(bald_error_core::Error::into_anyhow)?))
            }
        }
    }

    pub fn name(&self) -> &str {
        match self {
            Self::Lazy { name, .. } => name,
            Self::Parsed(object) => &object.name,
        }
    }

    pub fn data(&self) -> &'link [u8] {
        match self {
            Self::Lazy { data, .. } => data,
            Self::Parsed(object) => object.data,
        }
    }

    pub fn symbols(&self) -> MemberNames<'_> {
        match self {
            Self::Lazy { symbols, .. } => {
                MemberNames { defined: Cow::Borrowed(&symbols.defined), undefined: Cow::Borrowed(&symbols.undefined) }
            }
            Self::Parsed(object) => {
                let bald_archive_providers::Symbols { defined, undefined } = macho_archive_symbols(object);
                MemberNames { defined: Cow::Owned(defined), undefined: Cow::Owned(undefined) }
            }
        }
    }

    /// Definition bytes for an exporter probe, without reference summaries or hashes.
    pub fn defined_names(&self) -> impl Iterator<Item = &[u8]> + Clone {
        match self {
            ArchiveMember::Lazy { symbols, .. } => DefinedNames::Lazy(symbols.defined.iter().map(|name| name.bytes())),
            ArchiveMember::Parsed(object) => DefinedNames::Parsed {
                names: object
                    .symbols
                    .iter()
                    .filter(|symbol| {
                        !symbol.is_stab()
                            && symbol.is_ext()
                            && (symbol.is_defined_sect()
                                || symbol.is_common()
                                || symbol.is_absolute()
                                || symbol.n_type_field() == bald_macho_types::N_INDR)
                    })
                    .map(|symbol| object.sym_name(symbol)),
                started: false,
            },
        }
    }

    pub fn materialize(self) -> Result<macho_input::MachoObject<'link>> {
        match self {
            Self::Lazy { name, data, .. } => {
                macho_input::parse_bytes(name, data).map_err(bald_error_core::Error::into_anyhow)
            }
            Self::Parsed(object) => Ok(object),
        }
    }
}

pub struct LoadRequest<'view, 'arg> {
    pub common: &'view CommonArgs<'arg>,
    pub entry: &'view str,
    /// Record original IR resolution facts only for incremental output.
    pub incremental: bool,
    pub options: &'view MachoArgs,
    /// `-u`: names to resolve, from archives if need be.
    pub undefined: &'view [String],
    /// Re-exported stubs already located and parsed in this link.
    pub reexports: &'view bald_macho_reexport_memo::Memo,
    /// `--print-symbol-order=FILE`.
    pub print_symbol_order: Option<&'view std::path::Path>,
}

#[derive(Clone, Copy)]
pub enum DylibKind {
    Binary,
    Tbd,
}

pub struct LoadedInputs<'link> {
    pub loader_exports: Vec<Vec<u8>>,
    pub loader_weak_exports: Vec<Vec<u8>>,
    /// The loader's thread-local exports, sorted.
    pub loader_thread_local_exports: Vec<Vec<u8>>,
    pub lto_hidden_definitions: rustc_hash::FxHashSet<Vec<u8>>,
    pub lto_facts: bald_macho_core::LtoFacts,
    pub lto_references: Vec<(Vec<u8>, bool)>,
    pub paths: Vec<PathBuf>,
    pub duplicate_archives: Vec<PathBuf>,
    pub hidden_archives: Vec<PathBuf>,
    pub objects: Vec<macho_input::MachoObject<'link>>,
    pub dylib_paths: Vec<(PathBuf, DylibKind, bool, &'link [u8])>,
    pub target_cputype: i32,
    pub target_subtype: Option<i32>,
    pub dylib_places: Places,
    pub lto_objects: Vec<(PathBuf, &'link [u8])>,
    /// Strong IR imports remain resolution references even when LTO drops their caller.
    pub lto_strong_references: Vec<Vec<u8>>,
    /// `--lto-emit-llvm`: the optimized bitcode, which is the output.
    pub lto_emitted: Option<&'link [u8]>,
    /// An auto-linked library or framework that was not found, for
    /// `--strict-auto-link` to warn of.
    pub missing_autolinks: Vec<String>,
    /// Warnings for objects left out for being built for another `-arch`.
    pub foreign_objects: Vec<String>,
}
pub enum LoadedInput<'link> {
    Object(macho_input::MachoObject<'link>),
    Dylib(PathBuf, DylibKind, bool, &'link [u8]),
    Archive(Vec<ArchiveMember<'link>>),
    WholeArchive(Vec<macho_input::MachoObject<'link>>),
    ObjcArchive(Vec<macho_input::MachoObject<'link>>, Vec<ArchiveMember<'link>>),
    /// A bitcode input, with its path.
    Bitcode(String, &'link [u8]),
    ArchiveBitcode {
        source_order: Vec<usize>,
        forced: Vec<macho_input::MachoObject<'link>>,
        members: Vec<ArchiveMember<'link>>,
        bitcode: Vec<(String, Option<String>, &'link [u8])>,
        whole: bool,
    },
}

/// `-why_load` for members loaded without a symbol, before those a symbol
/// loads, as ld64.lld reports them while reading its command line.
#[cold]
pub fn print_forced_loads(inputs: &[bald_args_common::Input<'_>], loaded: &[LoadedInput<'_>]) -> std::io::Result<()> {
    use std::io::Write;
    let mut stdout = std::io::stdout().lock();
    for (input, loaded) in inputs.iter().zip(loaded) {
        let (objects, bitcode, whole) = match loaded {
            LoadedInput::WholeArchive(objects) => (objects, &[][..], true),
            LoadedInput::ObjcArchive(objects, _) => (objects, &[][..], false),
            LoadedInput::ArchiveBitcode { forced, bitcode, whole, .. } => {
                (forced, if *whole { &bitcode[..] } else { &[][..] }, *whole)
            }
            LoadedInput::Object(_) | LoadedInput::Dylib(..) | LoadedInput::Archive(_) | LoadedInput::Bitcode(..) => {
                continue;
            }
        };
        let reason = match (whole, input.whole_archive) {
            (false, _) => "-ObjC",
            (true, true) => "-force_load",
            (true, false) => "-all_load",
        };
        let names =
            objects.iter().map(|object| object.name.as_str()).chain(bitcode.iter().map(|(name, ..)| name.as_str()));
        for name in names {
            writeln!(stdout, "{reason} forced load of {name}")?;
        }
    }
    stdout.flush()
}

#[derive(Default)]
pub struct LoadedState<'link> {
    pub lto_hidden_definitions: rustc_hash::FxHashSet<Vec<u8>>,
    pub lto_facts: bald_macho_core::LtoFacts,
    pub lto_references: Vec<(Vec<u8>, bool)>,
    pub input_order: Option<Box<rustc_hash::FxHashMap<usize, (usize, usize)>>>,
    pub next_input: usize,
    pub hidden_archives: Vec<PathBuf>,
    pub extra_linker_options: Vec<Vec<String>>,
    pub autolink_seen: rustc_hash::FxHashSet<PathBuf>,
    /// The options already obeyed, as objects repeat them and more objects load.
    pub autolink_done: rustc_hash::FxHashSet<Vec<String>>,
    pub dylib_places: Places,
    pub autolink_options: rustc_hash::FxHashMap<PathBuf, (bool, String)>,
    /// The place in the search of each member of an archive that an object
    /// asked for. The next extraction takes these.
    pub autolink_before: Vec<usize>,
    pub objects: Vec<macho_input::MachoObject<'link>>,
    pub dylibs: Vec<(PathBuf, DylibKind, bool, &'link [u8])>,
    pub archive_members: Vec<ArchiveMember<'link>>,
    pub bitcode: Vec<bald_llvm_lto::native::NativeInput<'link>>,
    pub lto_objects: Vec<(PathBuf, &'link [u8])>,
    pub lto_strong_references: rustc_hash::FxHashSet<Vec<u8>>,
    /// `--lto-emit-llvm`: the optimized bitcode, which is the output.
    pub lto_emitted: Option<&'link [u8]>,
    pub bitcode_members: Vec<(String, bald_llvm_lto::native::NativeInput<'link>)>,
}

/// Leave out objects built for another architecture than an explicit
/// `-arch`, as ld64 and ld64.lld skip them, warning; `dropped` collects the
/// warnings. Their definitions are missing, so references to them are
/// reported undefined.
pub fn drop_foreign_objects(
    objects: &mut Vec<bald_macho_input::MachoObject<'_>>,
    arch: Option<bald_args_macho::TargetArch>,
    target_cputype: i32,
    dropped: &mut Vec<String>,
) {
    let Some(arch) = arch.filter(|_| bald_macho_core::Arch::from_cputype(target_cputype).is_some()) else {
        return;
    };
    objects.retain(|object| {
        if object.cputype == target_cputype {
            return true;
        }
        let found = match bald_macho_core::Arch::from_cputype(object.cputype) {
            Some(bald_macho_core::Arch::Arm64) => "arm64".to_string(),
            Some(bald_macho_core::Arch::X86_64) => "x86_64".to_string(),
            Some(bald_macho_core::Arch::Arm) => {
                bald_args_macho::TargetArch::from_macho(object.cputype, object.cpusubtype)
                    .expect("ARM target")
                    .name()
                    .to_string()
            }
            None => format!("cputype {}", object.cputype),
        };
        dropped.push(format!(
            "{} has architecture {found} which is incompatible with target architecture {arch}",
            object.name
        ));
        false
    });
}

/// `-t`: the objects and dynamic libraries loaded, one to a line.
pub fn trace_loaded_inputs(
    objects: &[bald_macho_input::MachoObject<'_>],
    dylibs: &[(std::path::PathBuf, DylibKind, bool, &[u8])],
) -> std::io::Result<()> {
    use std::io::Write;
    let mut stdout = std::io::stdout().lock();
    for object in objects {
        stdout.write_all(&bald_input_file_name::restore(object.name.as_bytes()))?;
        writeln!(stdout)?;
    }
    for (path, _, _, _) in dylibs {
        stdout.write_all(path.as_os_str().as_encoded_bytes())?;
        writeln!(stdout)?;
    }
    stdout.flush()
}

#[cfg(test)]
mod archive_hash_tests {
    use super::*;

    #[test]
    fn lazy_definition_names_borrow_bytes_and_clone_the_current_position() {
        let names = [b"".as_slice(), b"same", b"\xff", b"same"];
        let member = ArchiveMember::Lazy {
            name: "member".into(),
            data: b"",
            symbols: bald_macho_archive_scan::ArchiveSymbols {
                defined: names.map(macho_input::SymbolName::new).to_vec(),
                data: vec![false; names.len()],
                undefined: vec![macho_input::SymbolName::new(b"unused")],
            },
        };
        let mut names_iter = member.defined_names();
        assert_eq!(names_iter.size_hint(), (4, Some(4)));
        assert_eq!(names_iter.next(), Some(names[0]));
        assert_eq!(names_iter.clone().count(), 3);
        assert_eq!(names_iter.clone().collect::<Vec<_>>(), names[1..]);
        let folded = names_iter.fold(Vec::new(), |mut result, name| {
            result.push(name);
            result
        });
        assert_eq!(folded, names[1..]);
        assert_eq!(folded[0].as_ptr(), names[1].as_ptr());
    }

    #[test]
    fn parsed_iterator_keeps_optional_flat_map_bounds_and_cloned_filter_state() {
        let names = [b"".as_slice(), b"first", b"", b"\xff", b"first"];
        let predicate = |name: &&[u8]| !name.is_empty();
        let mut old = std::iter::empty()
            .chain(Some(&names).into_iter().flat_map(|names| names.iter().copied().filter(predicate)));
        let mut new = DefinedNames::<std::iter::Empty<&[u8]>, _>::Parsed {
            names: names.iter().copied().filter(predicate),
            started: false,
        };
        loop {
            assert_eq!(old.size_hint(), new.size_hint());
            assert_eq!(old.clone().count(), new.clone().count());
            assert_eq!(old.clone().collect::<Vec<_>>(), new.clone().collect::<Vec<_>>());
            let expected = old.next();
            assert_eq!(expected, new.next());
            if expected.is_none() {
                break;
            }
        }
        assert_eq!(old.size_hint(), new.size_hint());
    }
}
