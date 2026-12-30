use anyhow::{Context, Result, bail};
use bald_input_load::{InputContext, mmap_input_opened};
use bald_macho_core::Arch;
use bald_macho_driver_selection::shadow;
use bald_macho_dylib::MachoDylib;
use bald_macho_input::MachoObject;
use bald_macho_load_types::DylibKind;
use bald_macho_stub_prepare::prepare;
use bald_par::{Par, ParIteratorExt};
use bald_symbol_pattern::bytes::BytePattern;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

mod cache;
use bald_macho_dylib_directives as directives;
use bald_macho_dylib_search::{
    find_outside_stub, find_reexport_fallback, find_reexport_search, is_public_location, note_relative_lookup,
    tbd_for_install_name,
};

/// Origin bytes, whether the dependency is required, and inherited hidden names.
type ReexportSource<'a> = (PathBuf, &'a [u8], bool, FxHashSet<Vec<u8>>);
/// One input's walk: the dylib, the libraries it links implicitly, the stubs it
/// read, how many of those libraries directives redirected, and the libraries
/// whose exports follow the dylib's own.
type Walked = (MachoDylib, Vec<(MachoDylib, bool)>, Vec<PathBuf>, usize, Shared);
/// Libraries whose exports are part of a stub's, after those the stub lists.
/// Stubs that re-export one library share its parse: a copy for each would
/// take the exports times the stubs.
type Shared = Vec<Arc<MachoDylib>>;

pub struct DylibRequest<'a, 'link> {
    pub input_context: &'a InputContext<'link>,
    pub record_paths: bool,
    pub missing: Option<&'a bald_par::Mutex<Vec<PathBuf>>>,
    pub overrides: &'a [(String, PathBuf)],
    pub inputs: &'a [(PathBuf, DylibKind, bool, &'link [u8])],
    pub objects: &'a [MachoObject<'link>],
    pub target_cputype: i32,
    pub target_subtype: Option<i32>,
    pub platform: u32,
    /// The minimum OS version, packed: what `$ld$` directives match.
    pub min_os: u32,
    pub export_patterns: &'a [BytePattern],
    pub library_paths: &'a [PathBuf],
    pub framework_paths: &'a [PathBuf],
    pub no_default_search: bool,
    pub syslibroot: &'a [PathBuf],
    /// The output, when it is an executable: what `@executable_path` in a
    /// re-exported library's install name names.
    pub executable: Option<&'a Path>,
    pub runtime_paths: &'a [Vec<u8>],
    pub flat_namespace: bool,
    /// Re-exported stubs already located and parsed in this link.
    pub reexports: &'a bald_macho_reexport_memo::Memo,
    /// Diagnose every loaded unsafe library, including folded re-exports.
    pub app_extension_safe: bool,
    /// Link the public libraries a dylib re-exports directly, as ld64 does
    /// unless `-no_implicit_dylibs`; see `is_public_location`.
    pub implicit_dylibs: bool,
    /// Names to keep from the stubs as though an object imported them:
    /// `-u` and the export lists' plain names.
    pub roots: &'a [&'a [u8]],
}

pub struct ParsedDylibs {
    /// The inputs' dylibs, then the public libraries they re-export, by
    /// install name.
    pub dylibs: Vec<MachoDylib>,
    pub dependency_paths: Vec<PathBuf>,
    /// For each re-exported public library after the inputs, the input
    /// that re-exports it.
    pub implicit_parents: Vec<usize>,
    /// The further inputs that re-export a library, with its place in
    /// `dylibs`.
    pub other_parents: Vec<(usize, usize)>,
    /// Earlier re-export owners of explicit inputs, for symbol precedence.
    pub early_reexports: Option<Box<FxHashMap<usize, usize>>>,
    /// Synthetic providers whose references fulfil an explicit library input.
    pub previous_dylibs: Vec<bald_macho_types::PreviousDylib>,
    /// The further exports of each input, where [`parse_exports`] keeps them all.
    shared: Vec<Shared>,
}

/// The position of the first library that exports each name.
struct Exporters<'a>(FxHashMap<&'a [u8], usize>);

impl<'a> shadow::Firsts<&'a [u8]> for Exporters<'a> {
    #[inline]
    fn enter(&mut self, name: &'a [u8], input: usize) {
        let first = self.0.entry(name).or_insert(input);
        *first = (*first).min(input);
    }
}

impl ParsedDylibs {
    /// The first of the dylibs that exports each name, by its command-line
    /// position. Names borrow from the parse, so mapping a large umbrella such
    /// as libSystem copies none of its exports.
    pub fn first_exporters(&self, inputs: usize) -> FxHashMap<&[u8], usize> {
        let exports = self.dylibs.iter().map(|dylib| dylib.exports.len()).sum();
        let mut first = Exporters(FxHashMap::with_capacity_and_hasher(exports, Default::default()));
        // The position each shared library's exports were entered at.
        let mut entered: FxHashMap<*const MachoDylib, usize> = FxHashMap::default();
        for (index, dylib) in self.dylibs.iter().enumerate() {
            let parent = self.early_reexports.as_deref().and_then(|parents| parents.get(&index)).copied();
            let position = parent
                .unwrap_or_else(|| index.checked_sub(inputs).map_or(index, |implicit| self.implicit_parents[implicit]));
            let weak: FxHashSet<&[u8]> = dylib.weak_exports.iter().map(Vec::as_slice).collect();
            let shared = (self.shared.get(index).into_iter().flatten()).filter(|library| {
                shadow::again(entered.entry(Arc::as_ptr(library)).or_insert(usize::MAX), !weak.is_empty(), position)
            });
            let names = dylib.exports.iter().chain(shared.flat_map(|library| &library.exports));
            shadow::enter(&mut first, names.map(Vec::as_slice), |name| weak.contains(name), position);
        }
        first.0
    }

    /// Give an input its further exports.
    fn own_shared(&mut self, index: usize) {
        for library in self.shared.get_mut(index).map(std::mem::take).into_iter().flatten() {
            self.dylibs[index].exports.extend(library.exports.iter().cloned());
        }
    }

    /// Each library in `shared` once, and the places of each input's among them.
    fn distinct_shared(&mut self) -> (Shared, Vec<Vec<usize>>) {
        let mut distinct = Vec::new();
        let mut places: FxHashMap<*const MachoDylib, usize> = FxHashMap::default();
        let rows = (std::mem::take(&mut self.shared).into_iter())
            .map(|row| {
                (row.into_iter())
                    .map(|library| {
                        *places.entry(Arc::as_ptr(&library)).or_insert_with(|| {
                            distinct.push(library);
                            distinct.len() - 1
                        })
                    })
                    .collect()
            })
            .collect();
        (distinct, rows)
    }

    /// Give each input the trimmed exports of the libraries in its row.
    fn add_trimmed(&mut self, rows: &[Vec<usize>], trimmed: &[Vec<Vec<u8>>]) {
        for (dylib, row) in self.dylibs.iter_mut().zip(rows) {
            dylib.exports.extend(row.iter().flat_map(|&library| &trimmed[library]).cloned());
        }
    }
}

pub fn parse(par: &bald_par::Par, request: DylibRequest<'_, '_>) -> Result<ParsedDylibs> {
    cache::parse(par, request)
}

fn parse_uncached(par: &bald_par::Par, request: DylibRequest<'_, '_>, closed: &AtomicBool) -> Result<ParsedDylibs> {
    parse_inner::<false>(par, request, closed)
}

/// Resolve library ownership for lazy archive definitions before extraction. No final import scan is needed; retain
/// just the borrowed candidate names, or, with no `needed` names, every export.
pub fn parse_exports<'a>(
    par: &bald_par::Par,
    request: DylibRequest<'_, '_>,
    needed: Option<impl Iterator<Item = &'a [u8]> + Clone>,
) -> Result<ParsedDylibs> {
    let mut parsed = parse_inner::<true>(par, request, &AtomicBool::new(false))?;
    if let Some(needed) = needed {
        let (shared, rows) = parsed.distinct_shared();
        let dylibs = parsed.dylibs.len();
        let exports = |library: Arc<MachoDylib>| MachoDylib { exports: library.exports.clone(), ..Default::default() };
        parsed.dylibs.extend(shared.into_iter().map(exports));
        bald_macho_dylib_retain::retain_candidates(&mut parsed.dylibs, needed);
        let trimmed: Vec<_> = parsed.dylibs.drain(dylibs..).map(|library| library.exports).collect();
        parsed.add_trimmed(&rows, &trimmed);
    }
    Ok(parsed)
}

fn parse_inner<const EARLY: bool>(
    par: &Par,
    request: DylibRequest<'_, '_>,
    closed: &AtomicBool,
) -> Result<ParsedDylibs> {
    let DylibRequest {
        input_context,
        record_paths,
        missing,
        overrides,
        inputs,
        objects,
        target_cputype,
        target_subtype,
        platform,
        min_os,
        export_patterns,
        syslibroot,
        library_paths,
        framework_paths,
        no_default_search,
        executable,
        runtime_paths,
        flat_namespace,
        reexports,
        app_extension_safe,
        implicit_dylibs,
        roots,
    } = request;
    let public = |name: &str| implicit_dylibs && is_public_location(name);
    let arch = if EARLY {
        Arch::from_cputype(target_cputype)
    } else {
        objects.first().and_then(|object| Arch::from_cputype(object.cputype))
    };
    let arch_name = arch.map(|arch| match arch {
        Arch::Arm64 => "arm64",
        Arch::X86_64 => "x86_64",
        Arch::Arm => match target_subtype.map(|subtype| subtype & 0x00ff_ffff) {
            Some(bald_macho_types::CPU_SUBTYPE_ARM_V7S) => "armv7s",
            Some(bald_macho_types::CPU_SUBTYPE_ARM_V7K) => "armv7k",
            _ => "armv7",
        },
    });

    let target = arch_name.map(|arch| format!("{arch}-{}", bald_macho_tbd_syntax::platform_name(platform)));
    let arch_name = target.as_deref();
    // For large stubs, subtract object definitions from their undefined names
    // so the parser sees only imports a dylib could actually satisfy.
    let stub_bytes = inputs
        .iter()
        .filter(|(_, kind, _, _)| matches!(kind, DylibKind::Tbd))
        .map(|(_, _, _, data)| data.len())
        .sum::<usize>();
    let resolve_stub_imports = bald_performance_policy::macho::PRODUCTION.filter_stub_definitions(stub_bytes);
    let mut alias_roots = Vec::new();
    for object in objects.iter().filter(|object| object.has_indirect_symbols) {
        alias_roots.extend(
            object
                .symbols
                .iter()
                .filter(|s| !s.is_stab() && s.is_ext() && s.n_type_field() == bald_macho_types::N_INDR)
                .map(|s| object.indirect_target(s)),
        );
    }
    let roots = if alias_roots.is_empty() {
        roots
    } else {
        alias_roots.extend_from_slice(roots);
        &alias_roots
    };
    // Without any import, only a stub's metadata matters.
    let metadata_only = !EARLY
        && export_patterns.is_empty()
        && roots.is_empty()
        && !par.iter(objects).any(|object| {
            (object.symbols.iter())
                .any(|symbol| !symbol.is_stab() && symbol.is_ext() && symbol.is_undef() && !symbol.is_common())
        });

    let memo_context = bald_macho_reexport_memo::Context {
        syslibroot: syslibroot.to_vec(),
        library_paths: library_paths.to_vec(),
        framework_paths: framework_paths.to_vec(),
        no_default_search,
        arch: arch_name.map(str::to_owned),
        metadata_only,
    };
    let replay = |misses: &[PathBuf]| bald_macho_reexport_memo::replay(input_context.cache_recorder(), missing, misses);
    let search = bald_macho_driver_paths::Search {
        missing,
        syslibroot,
        dylibs_first: true,
        archives_only: false,
        no_defaults: no_default_search,
        print: false,
    };
    let outside = |name: &str, exists: &dyn Fn(&Path) -> bool| {
        find_outside_stub(name, (library_paths, framework_paths), &search, syslibroot, exists)
    };
    let external_search = |name: &str| {
        let (result, misses) = bald_macho_reexport_memo::noting(|exists| outside(name, exists));
        bald_macho_reexport_memo::External { misses, result }
    };
    // A stub parses alike as an input and as a re-export, whose parse only
    // matches more targets for Mac Catalyst: elsewhere one parse serves both.
    let shared_stub = |path: &Path, data: &[u8]| {
        (bald_macho_tbd_syntax::platform_name(platform) != "maccatalyst").then(|| bald_macho_reexport_memo::Stub {
            identity: std::fs::canonicalize(path).unwrap_or_else(|_| path.to_owned()),
            len: data.len(),
            arch: arch_name.map(str::to_owned),
            metadata_only,
        })
    };
    // Parsing is parallel, but collection stays ordered because the position is the dylib ordinal used by every bind.
    // The early pass walks the inputs before the archives as the main pass will, so it keeps each walk for the main
    // pass to take, and then needs no copy of the input stub's parse. Paths and misses are recorded only for
    // `-dependency_info`, which walks again.
    let reusable = missing.is_none() && !record_paths;
    // A walk also says whether it read live search paths, which keeps the
    // link off the self-contained-stub resolved cache.
    let walk_fresh = |par: &Par,
                      (path, kind, _, data): &(PathBuf, DylibKind, bool, &[u8])|
     -> anyhow::Result<(Walked, bool)> {
        let searched = AtomicBool::new(false);
        // Each classic binary dylib's dependencies it re-exports only if
        // they name it as their umbrella, by the dylib's path.
        let umbrella_children: bald_par::Mutex<FxHashMap<PathBuf, Vec<String>>> =
            bald_par::Mutex::new(FxHashMap::default());
        // The dependencies `-flat_namespace` alone loads, by the dylib's path.
        let flat_only: bald_par::Mutex<FxHashMap<PathBuf, Vec<String>>> = bald_par::Mutex::new(FxHashMap::default());
        let parse_implicit = |path: &Path, data: &[u8]| {
            let parse = || bald_macho_dylib::parse_tbd_implicit(path, data, arch_name, metadata_only);
            match shared_stub(path, data) {
                Some(stub) => reexports.stub(stub, parse),
                None => parse().map(Arc::new),
            }
            .map_err(bald_error_core::Error::into_anyhow)
        };
        let parse_bytes = |path: &Path, data: &[u8]| -> anyhow::Result<_> {
            if bald_macho_dylib::is_tbd(data) {
                let input = bald_macho_reexport_memo::Input {
                    path: path.to_owned(),
                    bytes: (data.as_ptr() as usize, data.len()),
                    arch: arch_name.map(str::to_owned),
                    metadata_only,
                };
                let parse = || bald_macho_tbd_cache::parse(input_context, path, data, arch_name, metadata_only);
                return reexports
                    .input(input, EARLY && !reusable, || match shared_stub(path, data) {
                        Some(stub) => reexports.stub(stub, parse).map(|parsed| MachoDylib::clone(&parsed)),
                        None => parse(),
                    })
                    .map_err(bald_error_core::Error::into_anyhow);
            }
            let name = path.display().to_string();
            let (dependencies, children, minimum) = bald_macho_dylib_search::binary_dependencies_with_minimum(
                data,
                &name,
                target_cputype,
                target_subtype,
                platform,
                flat_namespace,
            )?;
            let mut dylib = bald_macho_dylib::parse_dylib_bytes(&name, data, target_cputype, target_subtype)
                .map_err(bald_error_core::Error::into_anyhow)?;
            if flat_namespace {
                let only: Vec<String> =
                    dependencies.iter().filter(|name| !dylib.reexported.contains(name)).cloned().collect();
                flat_only.with(|map| map.insert(path.to_owned(), only));
            }
            dylib.reexported.extend(dependencies);
            if !children.is_empty() {
                dylib.reexported.extend(children.iter().cloned());
                umbrella_children.with(|map| map.insert(path.to_owned(), children));
            }
            if minimum > min_os {
                let version = |v: u32| format!("{}.{}.{}", v >> 16, v >> 8 & 255, v & 255);
                dylib.warnings.push(format!(
                    "{name} has version {}, which is newer than target minimum of {}",
                    version(minimum),
                    version(min_os),
                ));
            }
            Ok(dylib)
        };
        // Locate, canonicalize, open and parse a direct re-export, once per link.
        let located = |name: &str| {
            reexports.located(&memo_context, name, || {
                // `locate` starts with the external search, whose answer
                // and misses are shared with the inline check.
                let external = reexports.external(&memo_context, name, || external_search(name));
                let (stub, misses) = match external.result.path() {
                    Some(stub) => (Some(stub.to_path_buf()), external.misses.clone()),
                    None => {
                        let from = (path.as_path(), *data, target_cputype, target_subtype);
                        note_relative_lookup(input_context.cache_recorder(), name, path);
                        let (stub, more) = bald_macho_reexport_memo::noting(|exists| {
                            find_reexport_fallback(syslibroot, name, from, executable, runtime_paths, arch_name, exists)
                        });
                        (stub, [external.misses.as_slice(), &more].concat())
                    }
                };
                let stub = stub?;
                let identity = std::fs::canonicalize(&stub).unwrap_or_else(|_| stub.clone());
                let file = bald_input_load::open_input_early(input_context, &stub);
                let bytes = match file.as_ref() {
                    Some(mut handle) => {
                        let mut bytes = Vec::new();
                        std::io::Read::read_to_end(&mut handle, &mut bytes).ok().map(|_| bytes)
                    }
                    None => std::fs::read(&stub).ok(),
                };
                let parsed = (bytes.filter(|bytes| bald_macho_dylib::is_tbd(bytes)))
                    .and_then(|bytes| Some((parse_implicit(&stub, &bytes).ok()?, bytes)));
                Some(bald_macho_reexport_memo::Located { misses, stub, identity, parsed, file })
            })
        };
        // An umbrella's parse takes about as long as finding and reading the stubs it inlines that are found outside
        // it. Start on those its text names while it parses: the memo replays nothing until asked, so a name the walk
        // never asks about costs only this work.
        let guess = |par: &Par| {
            let text = bald_macho_dylib::is_tbd(data).then(|| std::str::from_utf8(data).ok()).flatten();
            let names = text.map(bald_macho_tbd_syntax::guess_inlined_install_names).unwrap_or_default();
            (par.iter(&names))
                .filter(|name| !name.starts_with('@') && !overrides.iter().any(|(install, _)| install == *name))
                .for_each(|name| {
                    if reexports.external(&memo_context, name, || external_search(name)).result.overrides_inline() {
                        located(name);
                    }
                });
        };
        let mut dylib = par.join(|_| parse_bytes(path, data), guess).0?;
        let directive_target = directives::Target::of(platform, min_os, data);
        // As ld64 does, a library the stub inlines is taken from its own document unless
        // `-dylib_file` or a `-L`/`-F` directory supplies it, not from the SDK (LLD #193646).
        let external_inline = |name: &str| {
            // Inline resolution now observes live search paths; such a row
            // cannot use the self-contained-stub resolved cache.
            searched.store(true, Ordering::Relaxed);
            let cache = input_context.cache_recorder();
            if overrides.iter().any(|(install, path)| install == name && bald_input_probe::is_file(cache, path)) {
                return true;
            }
            if name.starts_with('@') {
                let external = external_search(name);
                replay(&external.misses);
                return external.result.overrides_inline();
            }
            let external = reexports.external(&memo_context, name, || external_search(name));
            replay(&external.misses);
            external.result.overrides_inline()
        };
        // Search for every library the stub inlines at once; the walk
        // through them below replays each answer in order.
        (par.iter(&dylib.inlined))
            .filter(|inlined| inlined.reexported && !inlined.install_name.starts_with('@'))
            .for_each(|inlined| {
                reexports.external(&memo_context, &inlined.install_name, || external_search(&inlined.install_name));
            });
        let (libraries, hidden, redirected) =
            prepare(&mut dylib, directive_target, app_extension_safe, &public, &external_inline);
        // A re-export's search after `-dylib_file`: `-L`/`-F`, the SDK, then relative to its source.
        let locate = |install_name: &str, (from, from_data): (&Path, &[u8]), exists: &dyn Fn(&Path) -> bool| {
            find_reexport_search(install_name, library_paths, framework_paths, &search, exists)
                .or_else(|| tbd_for_install_name(syslibroot, install_name, exists))
                .or_else(|| {
                    note_relative_lookup(input_context.cache_recorder(), install_name, from);
                    let from = (from, from_data, target_cputype, target_subtype);
                    find_reexport_fallback(syslibroot, install_name, from, executable, runtime_paths, arch_name, exists)
                })
        };
        // Locate, canonicalize and parse the direct re-exports in parallel,
        // once per link. The walk below still maps each in order, replays
        // its missed probes, and takes the parse only for the same bytes.
        // Each is opened here once too, since opens dominate the walk, and
        // every walk (libSystem's aliases among them) maps that file.
        let prefetched: FxHashMap<_, _> = (par.iter(&dylib.reexported))
            .filter(|name| !name.starts_with('@') && !overrides.iter().any(|(install, _)| install == *name))
            .filter_map(|name| {
                let located = located(name)?;
                Some((name.clone(), located))
            })
            .collect();
        let mut dependency_paths = Vec::new();
        let mut implicit: Vec<(MachoDylib, bool)> = libraries.into_iter().map(|library| (library, true)).collect();
        // Each re-exported install name, the index in `implicit` of
        // the library re-exporting it (None: the input itself), and the
        // index in `froms` of the file re-exporting it.
        let mut queue: Vec<(String, Option<usize>, usize)> =
            (dylib.reexported.drain(..)).map(|name| (name, None, 0)).collect();
        // The loader classifies DylibKind from bytes, not file extensions.
        // Text-stub promises stay required through binary intermediates.
        let mut froms: Vec<ReexportSource<'_>> = Vec::new();
        if !queue.is_empty() {
            froms.push((path.clone(), data, matches!(kind, DylibKind::Tbd), hidden));
            searched.store(true, Ordering::Relaxed);
        }
        let mut seen: FxHashSet<(PathBuf, Option<usize>)> = Default::default();
        // Public libraries whose next visit adds nothing, as each owns what it
        // re-exports, and whether their missing re-exports were errors.
        let mut settled: FxHashMap<PathBuf, bool> = Default::default();
        let mut shared = Shared::new();
        while let Some((install_name, owner, from)) = queue.pop() {
            // ld64 re-exports such a dependency only if it is found and
            // names the re-exporting dylib's file leaf as its umbrella.
            let from_path = &froms[from].0;
            let umbrella = umbrella_children
                .with(|map| map.get(from_path).is_some_and(|children| children.contains(&install_name)))
                .then(|| from_path.file_name().and_then(|leaf| leaf.to_str()).unwrap_or(""));
            let replacement =
                overrides.iter().rev().find(|(name, _)| name == &install_name).map(|(_, path)| path.clone());
            let exists = |path: &Path| {
                let found = bald_input_probe::exists(input_context.cache_recorder(), path);
                if !found && let Some(missing) = missing {
                    missing.with(|missing| missing.push(path.to_owned()));
                }
                found
            };
            let replacement = replacement.filter(|path| {
                let cache = input_context.cache_recorder();
                if bald_input_probe::is_file(cache, path) {
                    if std::fs::File::open(path).is_ok() {
                        return true;
                    }
                    // An unreadable file records no miss: relink fully until it is readable.
                    bald_input_cache_state::veto_null(cache);
                }
                dylib.warnings.push(format!(
                    "ignoring -dylib_file option {install_name}:{}: cannot open replacement",
                    path.display()
                ));
                false
            });
            let explicit = replacement.is_some();
            let direct = (from == 0 && !explicit).then(|| prefetched.get(&install_name)).flatten().map(Arc::as_ref);
            if let Some(direct) = direct {
                replay(&direct.misses);
            }
            let Some(stub) = replacement.or_else(|| direct.map(|direct| direct.stub.clone())).or_else(|| {
                let (from_path, from_data, _, _) = &froms[from];
                locate(&install_name, (from_path.as_path(), *from_data), &exists)
            }) else {
                // As Apple's ld does, `-flat_namespace` goes without a dylib's
                // missing dependency. Open MPI links programs with a library
                // whose dependency is not installed yet; lld refuses that.
                if !froms[from].2 || umbrella.is_some() {
                    continue;
                }
                bail!("{}: unable to locate re-export with install name {install_name}", froms[from].0.display());
            };
            let identity = match direct {
                Some(direct) => direct.identity.clone(),
                None => std::fs::canonicalize(&stub).unwrap_or_else(|_| stub.clone()),
            };
            if !seen.insert((identity.clone(), owner))
                || settled.get(&identity).is_some_and(|&all| all || !froms[from].2)
            {
                continue;
            }
            let nested =
                { mmap_input_opened(par, input_context, &stub, direct.and_then(|direct| direct.file.as_ref())) }
                    .and_then(|data| {
                        let is_tbd = bald_macho_dylib::is_tbd(data);
                        let parsed = match direct.and_then(|direct| direct.parsed.as_ref()) {
                            Some((parsed, bytes)) if bytes == data => parsed.clone(),
                            _ if is_tbd => parse_implicit(&stub, data)?,
                            _ => return Ok((parse_bytes(&stub, data)?, None, false, data)),
                        };
                        // A private library's exports go to the input as they
                        // are, unless directives or the input change them.
                        let whole = matches!(kind, DylibKind::Tbd)
                            && owner.is_none()
                            && !flat_namespace
                            && !metadata_only
                            && froms[from].3.is_empty()
                            && parsed.inlined.is_empty()
                            && (!public(&parsed.install_name) || !parsed.allowable_clients.is_empty())
                            && !parsed.exports.iter().any(|name| name.starts_with(b"$ld$"));
                        Ok(if whole {
                            (without_exports(&parsed), Some(parsed), is_tbd, data)
                        } else {
                            (MachoDylib::clone(&parsed), None, is_tbd, data)
                        })
                    });
            let (mut nested, whole, is_tbd, nested_data) = match nested {
                Ok(nested) => nested,
                Err(error) if explicit => {
                    return Err(error).with_context(|| format!("-dylib_file {install_name}:{}", stub.display()));
                }
                Err(error) if (froms[from].2 || flat_namespace) && umbrella.is_none() => {
                    return Err(error)
                        .with_context(|| format!("{}: loading re-export {install_name}", froms[from].0.display()));
                }
                Err(_) => continue,
            };
            if let Some(leaf) = umbrella
                && bald_macho_parent_umbrella::parent_umbrella(&install_name, nested_data, target_cputype) != Some(leaf)
            {
                continue;
            }
            let is_public = public(&nested.install_name);
            let (libraries, mut hidden, _) =
                prepare(&mut nested, directive_target, app_extension_safe, &public, &external_inline);
            implicit.extend(libraries.into_iter().map(|library| (library, true)));
            if !is_public {
                let inherited = &froms[from].3;
                nested.own_exports =
                    nested.exports.iter().take(nested.own_exports).filter(|n| !inherited.contains(*n)).count();
                nested.exports.retain(|name| !inherited.contains(name));
                nested.weak_exports.retain(|name| !inherited.contains(name));
                hidden.extend(inherited.iter().cloned());
            }
            let reexported = std::mem::take(&mut nested.reexported);
            if !reexported.is_empty() {
                let required = froms[from].2 || is_tbd;
                froms.push((stub.clone(), nested_data, required, hidden));
            }
            let nested_from = froms.len().saturating_sub(1);
            if record_paths {
                dependency_paths.push(stub);
            }
            let owner = if is_public && nested.allowable_clients.is_empty() {
                if !record_paths && nested.warnings.is_empty() {
                    *settled.entry(identity).or_default() |= froms[from].2 || is_tbd;
                }
                nested.own_exports = nested.exports.len();
                if let Some(index) = implicit.iter().position(|(lib, _)| lib.install_name == nested.install_name) {
                    bald_macho_dylib_merge::merge(&mut implicit[index].0, nested);
                    Some(index)
                } else {
                    implicit.push((nested, is_tbd));
                    Some(implicit.len() - 1)
                }
            } else {
                let into = match owner {
                    Some(index) => &mut implicit[index].0,
                    None => &mut dylib,
                };
                if app_extension_safe && nested.app_extension_unsafe {
                    into.warnings
                        .push(format!("using '-application_extension' with unsafe dylib: {}", nested.install_name));
                }
                into.warnings.append(&mut nested.warnings);
                if flat_namespace {
                    let only = flat_only.with(|m| m.get(&froms[from].0).is_some_and(|all| all.contains(&install_name)));
                    bald_macho_stub_prepare::inherit_flat(into, &nested, only);
                }
                let before = into.exports.len();
                bald_macho_stub_prepare::absorb(into, &mut nested);
                // Exports taken after a shared library's follow them.
                if owner.is_none() && !shared.is_empty() && dylib.exports.len() > before {
                    let exports = dylib.exports.split_off(before);
                    shared.push(Arc::new(MachoDylib { exports, ..Default::default() }));
                }
                shared.extend(whole);
                owner
            };
            queue.extend(reexported.into_iter().map(|name| (name, owner, nested_from)));
        }
        Ok(((dylib, implicit, dependency_paths, redirected, shared), searched.into_inner()))
    };
    let walk_key = |(path, _, _, data): &(PathBuf, DylibKind, bool, &[u8])| bald_macho_reexport_memo::Input {
        path: path.clone(),
        bytes: (data.as_ptr() as usize, data.len()),
        arch: arch_name.map(str::to_owned),
        metadata_only,
    };
    let walk = |par: &Par, input: &(PathBuf, DylibKind, bool, &[u8])| -> anyhow::Result<Walked> {
        let kept = (!EARLY && reusable).then(|| reexports.take_walk::<(Walked, bool)>(&walk_key(input))).flatten();
        let (walked, searched) = match kept {
            Some(kept) => kept,
            None => {
                let fresh = walk_fresh(par, input)?;
                if EARLY && reusable {
                    reexports.keep_walk(walk_key(input), fresh.clone());
                }
                fresh
            }
        };
        if searched {
            closed.store(false, Ordering::Relaxed);
        }
        Ok(walked)
    };
    // A stub's walk sees only its bytes and its file's real location (its
    // `@loader_path`), so inputs naming one file, as libSystem's `-lc` and
    // `-lm` aliases do, walk alike. When no open, probe or miss is recorded,
    // walk each such file once and copy the result to the others.
    let first: Vec<usize> = if missing.is_none() && bald_input_load::only_opens(input_context) {
        let mut seen: FxHashMap<PathBuf, usize> = FxHashMap::default();
        let real: Vec<Option<PathBuf>> = (par.iter(inputs))
            .map(|(path, kind, _, _)| {
                matches!(kind, DylibKind::Tbd).then(|| std::fs::canonicalize(path).ok()).flatten()
            })
            .collect();
        (real.into_iter().enumerate())
            .map(|(index, real)| {
                let Some(real) = real else { return index };
                let first = *seen.entry(real).or_insert(index);
                if inputs[first].3 == inputs[index].3 { first } else { index }
            })
            .collect()
    } else {
        (0..inputs.len()).collect()
    };
    // The largest stubs take longest: start them first, on the threads
    // that steal, which take the earliest spawned.
    let mut order: Vec<usize> = (0..inputs.len()).filter(|&index| first[index] == index).collect();
    order.sort_by_key(|&index| std::cmp::Reverse(inputs[index].3.len()));
    let slots: Vec<bald_par::Once<Result<Walked>>> = inputs.iter().map(|_| bald_par::Once::new()).collect();
    par.scope(|_, scope| {
        for &index in &order {
            let (walk, slots) = (&walk, &slots);
            scope.spawn(move |par, _| {
                let _ = slots[index].set(walk(par, &inputs[index]));
            });
        }
    });
    let mut walked =
        (slots.into_iter()).map(|slot| slot.into_inner().transpose()).collect::<Result<Vec<Option<Walked>>>>()?;
    // A warning may name the input, so a walk that warned is not copied.
    let warned =
        |walk: &Walked| !walk.0.warnings.is_empty() || walk.1.iter().any(|(library, _)| !library.warnings.is_empty());
    let copied: Vec<bool> = (first.iter().enumerate())
        .map(|(index, &first)| first != index && walked[first].as_ref().is_some_and(|walk| !warned(walk)))
        .collect();
    let rewalked: Vec<Walked> = (par.iter(&first).enumerate())
        .filter(|&(index, &first)| first != index && !copied[index])
        .map_par(|par, (index, _)| walk(par, &inputs[index]))
        .collect::<anyhow::Result<_>>()?;
    // Narrowing gives a copy its first input's narrowed exports, so until
    // then a copy needs no exports of its own: copy all but them.
    let narrowed = !EARLY && !metadata_only;
    let mut aliases: Vec<Option<usize>> = vec![None; inputs.len()];
    let mut rewalked = rewalked.into_iter();
    for index in 0..inputs.len() {
        if walked[index].is_some() {
            continue;
        }
        if !copied[index] {
            walked[index] = rewalked.next();
            continue;
        }
        let source = walked[first[index]].as_mut().expect("first input walked");
        walked[index] = Some(if narrowed {
            aliases[index] = Some(first[index]);
            let exports = std::mem::take(&mut source.0.exports);
            let copy = source.clone();
            source.0.exports = exports;
            copy
        } else {
            source.clone()
        });
    }
    let mut result = ParsedDylibs {
        dylibs: Vec::with_capacity(inputs.len()),
        dependency_paths: Vec::new(),
        implicit_parents: Vec::new(),
        other_parents: Vec::new(),
        early_reexports: None,
        previous_dylibs: Vec::new(),
        shared: Vec::with_capacity(inputs.len()),
    };
    let mut implicit = Vec::new();
    for (parent, (dylib, libraries, paths, redirected, shared)) in walked.into_iter().flatten().enumerate() {
        result.dylibs.push(dylib);
        result.shared.push(shared);
        result.dependency_paths.extend(paths);
        implicit
            .extend(libraries.into_iter().enumerate().map(|(index, library)| (library, parent, index < redirected)));
    }
    // As ld64 orders them: after the inputs, by install name, each once.
    implicit.sort_by(|((left, _), _, _), ((right, _), _, _)| left.install_name.cmp(&right.install_name));
    let mut is_stub: Vec<bool> = if EARLY {
        Vec::new()
    } else {
        (inputs.iter()).map(|(_, kind, _, _)| matches!(kind, DylibKind::Tbd)).collect()
    };
    // The first library of each install name, for those that can join one.
    let mut by_name = FxHashMap::default();
    if implicit.iter().any(|(_, _, previous)| !previous) {
        for (index, dylib) in result.dylibs.iter().enumerate() {
            by_name.entry(dylib.install_name.clone()).or_insert(index);
        }
    }
    for ((library, tbd), parent, previous) in implicit {
        let symbols = previous.then(|| library.exports.clone());
        let found = (!previous).then(|| by_name.get(&library.install_name).copied()).flatten();
        let provider = if let Some(index) = found {
            result.other_parents.push((index, parent));
            if index < inputs.len() && parent < index {
                closed.store(false, Ordering::Relaxed);
                result
                    .early_reexports
                    .get_or_insert_with(Default::default)
                    .entry(index)
                    .and_modify(|old| *old = (*old).min(parent))
                    .or_insert(parent);
            }
            result.own_shared(index);
            // An alias takes the list of its first input as a whole.
            for (_, shared) in aliases.iter().zip(&mut result.shared).filter(|(first, _)| **first == Some(index)) {
                shared.clear();
            }
            bald_macho_dylib_merge::merge(&mut result.dylibs[index], library);
            index
        } else {
            by_name.entry(library.install_name.clone()).or_insert(result.dylibs.len());
            result.dylibs.push(library);
            result.implicit_parents.push(parent);
            if !EARLY {
                is_stub.push(tbd);
            }
            result.dylibs.len() - 1
        };
        if let Some(symbols) = symbols {
            result.previous_dylibs.push(bald_macho_types::PreviousDylib { provider, parent, symbols });
        }
    }
    if !EARLY && !metadata_only {
        let stubs = (&is_stub[..], &aliases[..]);
        let (shared, rows) = result.distinct_shared();
        let trimmed = bald_macho_dylib_retain::imported::keep_imported_exports(
            par,
            &mut result.dylibs,
            stubs,
            &shared,
            (objects, roots),
            resolve_stub_imports,
            export_patterns,
        );
        result.add_trimmed(&rows, &trimmed);
    }
    Ok(result)
}

/// A copy of a parsed library but for its exports.
fn without_exports(library: &MachoDylib) -> MachoDylib {
    MachoDylib {
        app_extension_unsafe: library.app_extension_unsafe,
        warnings: library.warnings.clone(),
        dead_strippable: library.dead_strippable,
        install_name: library.install_name.clone(),
        exports: Vec::new(),
        weak_exports: library.weak_exports.clone(),
        thread_local_exports: library.thread_local_exports.clone(),
        reexported: library.reexported.clone(),
        compatibility_version: library.compatibility_version,
        current_version: library.current_version,
        own_exports: 0,
        inlined: library.inlined.clone(),
        allowable_clients: library.allowable_clients.clone(),
        parent_umbrella: library.parent_umbrella.clone(),
        flat_inherited: library.flat_inherited.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// ld64's public locations: `/usr/lib` itself, and a framework's own
    /// binary at the top of `/System/Library/Frameworks`.
    #[test]
    fn public_locations_follow_ld64() {
        for path in [
            "/usr/lib/libobjc.A.dylib",
            "/System/Library/Frameworks/Foo.framework/Versions/A/Foo",
            "/System/Library/Frameworks/Foo.framework/Foo",
        ] {
            assert!(is_public_location(path), "{path}");
        }
        for path in [
            "/usr/lib/system/libsystem_c.dylib",
            "/usr/local/lib/libx.dylib",
            "/System/Library/Frameworks/Foo.framework/Resources/libBar.dylib",
            "/System/Library/Frameworks/Foo.framework/Frameworks/Bar.framework/Bar",
            "/System/Library/Frameworks/Foo.framework/Frameworks/Xfoo.framework/XFoo",
            "/System/Library/PrivateFrameworks/P.framework/P",
        ] {
            assert!(!is_public_location(path), "{path}");
        }
    }
}
