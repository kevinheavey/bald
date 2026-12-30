use anyhow::{Context, Result};
use bald_args_common::InputKind;
use bald_args_diagnostics::input_errors::{self, fail_on_all};
use bald_input_load::{InputContext, mmap_input_meta};
use bald_input_storage::par_collect_ok;
use bald_llvm_lto::native::NativeInput;
use bald_macho_archive_tentative::{ROUNDS, load_overrides};
use bald_macho_autolink::Asked;
use bald_macho_core::Arch;
use bald_macho_driver_archive::{extract_archive_members_in, load_archive};
use bald_macho_driver_lto::run_lto;
use bald_macho_driver_paths::{
    Search, find_framework, find_lib, is_compiler_runtime, macho_target_cputype, note_absent_reroots,
};
use bald_macho_fat::is_fat;
use bald_macho_input as macho_input;
use bald_macho_library_search::{Places, autolinked_names};
use bald_macho_load_types::{
    ArchiveMember, DylibKind, LoadRequest, LoadedInput, LoadedInputs, LoadedState, drop_foreign_objects,
    print_forced_loads, trace_loaded_inputs,
};
use bald_macho_types as macho;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};

/// A path, and whether it is loaded whole, weakly and lazily.
type InputPath = (PathBuf, bool, bool, bool);

pub fn load<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    request: LoadRequest<'_, '_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    phase: &mut dyn FnMut(&str),
    loaded_objects: &mut dyn FnMut(&[macho_input::MachoObject<'link>]),
) -> Result<LoadedInputs<'link>> {
    if request.options.dependency_info.is_some() {
        request.options.dependency_misses.with(Vec::clear);
    }
    let options = request.options;
    note_absent_reroots(input_context, &options.syslibroot, &[&request.common.lib_dirs, &options.framework_dirs]);
    // Preserve every argument position until dylib planning merges repeated install names and
    // their options: removing a repeated framework here shifts later needed/reexport/upward indices.
    let mut paths = Vec::with_capacity(request.common.inputs.len());
    let mut missing = Vec::new();
    // The names after this many missing ones need no search: their errors would not be printed.
    // Without -arch, one of them can still be the object that tells the target.
    let limit = diagnostics.error_limit();
    let limited = limit != 0 && options.arch.is_some() && !options.print_dylib_search;
    for input in &request.common.inputs {
        if limited && missing.len() > limit && matches!(input.kind, InputKind::Lib(_) | InputKind::Framework(_)) {
            continue;
        }
        let path = match resolve_input_path(input_context, &request, &input.kind) {
            Ok(path) => path,
            Err(error) => {
                missing.push((paths.len(), error));
                continue;
            }
        };
        let whole = input.whole_archive || (request.options.all_load && !is_compiler_runtime(&path));
        paths.push((path, whole, input.weak, input.lazy));
    }
    let target = macho_target_cputype(request.options.arch, &paths);
    let flags = (request.options.objc_load, request.options.arch_errors_fatal);
    if !missing.is_empty() {
        // Read the others as well, to report what is wrong with those.
        load_resolved_inputs(par, input_context, (&paths, missing), target, flags, diagnostics)?;
    }
    let target_cputype = target.0;
    let loader = request
        .options
        .bundle_loader
        .as_ref()
        .map(|path| {
            let data = bald_input_load::mmap_input(par, input_context, path)
                .with_context(|| format!("cannot read -bundle_loader {}", path.display()))?;
            bald_macho_dylib::parse_loader_bytes(&path.display().to_string(), data, target.0, target.1)
                .map_err(bald_error_core::Error::into_anyhow)
        })
        .transpose()?;
    let (loader_exports, loader_weak_exports, mut loader_thread_local_exports) = loader.map_or_else(
        || (Vec::new(), Vec::new(), Vec::new()),
        |loader| (loader.exports, loader.weak_exports, loader.thread_local_exports),
    );
    loader_thread_local_exports.sort_unstable();
    // A weak loader export, like a dylib's, does not keep an archive member
    // out: the search goes on for a strong definition.
    let loader_weak: FxHashSet<_> = loader_weak_exports.iter().map(Vec::as_slice).collect();
    let loader_names: FxHashSet<_> =
        loader_exports.iter().map(Vec::as_slice).filter(|name| !loader_weak.contains(name)).collect();
    let mut loaded = load_resolved_inputs(par, input_context, (&paths, Vec::new()), target, flags, diagnostics)?;
    if request.options.why_load {
        print_forced_loads(&request.common.inputs, &loaded).context("cannot write -why_load report")?;
    }
    let mut duplicate_archives = Vec::new();
    if request.options.warn_duplicate_libraries {
        let (mut seen, mut warned) = (FxHashSet::default(), FxHashSet::default());
        for ((path, _, _, _), input) in paths.iter().zip(&loaded) {
            if matches!(input, LoadedInput::Object(_) | LoadedInput::Bitcode(..) | LoadedInput::Dylib(..)) {
                continue;
            }
            let identity = std::fs::canonicalize(path).unwrap_or_else(|_| path.clone());
            if !seen.insert(identity.clone()) && warned.insert(identity) {
                duplicate_archives.push(path.clone());
            }
        }
    }
    if static_output(&request) {
        loaded.retain(|input| keep_static_input(input, diagnostics));
    }
    let mut preceding_members = dylibs_preceding_members(&loaded);
    let mut state = partition_loaded_inputs(loaded);
    let mut explicit_members = state.archive_members.len();
    state.hidden_archives = hidden_archives(input_context, &request)?;
    state.dylib_places = Places::command(state.dylibs.len());
    let mut foreign_objects = Vec::new();
    let arch = request.options.arch;
    drop_foreign_objects(&mut state.objects, arch, target_cputype, &mut foreign_objects);

    let autolink = |state: &mut LoadedState<'link>| {
        add_autolinked_libraries(par, input_context, state, &request, &paths, target, diagnostics)
    };
    let mut missing_autolinks = autolink(&mut state)?;
    phase("parse");
    let entries = if request.common.shared || request.options.bundle || request.common.relocatable {
        Vec::new()
    } else {
        bald_macho_core::entry_candidates(request.entry, request.options.static_executable)
    };
    let mut roots = archive_link_roots(&entries, request.common.init.as_deref(), &request.options.aliases);
    roots.extend(request.undefined.iter().map(|name| name.as_bytes()));
    roots.extend(
        request
            .options
            .exported_symbols
            .iter()
            .flatten()
            .filter(|name| !name.bytes().any(|byte| b"*?[".contains(&byte)))
            .map(|name| name.as_bytes()),
    );
    // ld64 references every import of a flat dylib from a flat executable.
    let own_roots = roots.len();
    if request.options.flat_namespace && !entries.is_empty() && !request.options.static_executable {
        for (path, _, _, data) in &state.dylibs {
            roots.extend(bald_macho_flat_imports::undefined_names(&path.to_string_lossy(), data, target_cputype));
        }
    }
    let flat_imports: FxHashSet<&[u8]> = roots[own_roots..].iter().copied().collect();
    loop {
        let native_only = state.bitcode.is_empty() && state.bitcode_members.is_empty();
        run_lto(
            par,
            input_context,
            &mut state,
            &request,
            diagnostics,
            &roots,
            phase,
            &mut |state, extra_roots| {
                if state.dylibs.is_empty() && loader_names.is_empty() {
                    return Ok(FxHashMap::default());
                }
                let preceding = vec![state.dylibs.len(); state.archive_members.len().max(1)];
                let first_subtype = state.objects.first().map(|object| object.cpusubtype);
                let (parsed, places) = parse_preceding_dylibs(
                    par,
                    input_context,
                    (&state.dylibs, &state.archive_members, first_subtype),
                    &request,
                    (&preceding, None, target_cputype),
                    Some(extra_roots),
                )?;
                let mut exporters: FxHashMap<_, _> = parsed
                    .first_exporters(&places)
                    .into_iter()
                    .filter_map(|(name, dylib)| {
                        state
                            .input_order
                            .as_ref()?
                            .get(&(state.dylibs[dylib].3.as_ptr() as usize))
                            .map(|&(position, _)| (name.to_vec(), position + 1))
                    })
                    .collect();
                // Rank zero is reserved for the loader, which precedes all inputs.
                exporters.extend(loader_names.iter().map(|name| (name.to_vec(), 0)));
                Ok(exporters)
            },
            &mut |state| {
                let before = (
                    state.objects.len(),
                    state.dylibs.len(),
                    state.archive_members.len(),
                    state.bitcode.len(),
                    state.bitcode_members.len(),
                );
                missing_autolinks.extend(autolink(state)?);
                Ok(before
                    != (
                        state.objects.len(),
                        state.dylibs.len(),
                        state.archive_members.len(),
                        state.bitcode.len(),
                        state.bitcode_members.len(),
                    ))
            },
        )?;
        // LTO owns the joint native/IR closure. Native-only links retain
        // read positions for interleaved inputs.
        if !native_only {
            break;
        }
        let preceding = if state.archive_members.len() > explicit_members && !state.dylibs.is_empty() {
            // Auto-linked archives come after all command-line libraries,
            // including dylibs that follow the requesting object.
            let mut preceding = preceding_members.take().unwrap_or_else(|| vec![0; explicit_members]);
            preceding.append(&mut state.autolink_before);
            Some(preceding)
        } else {
            preceding_members.take()
        };
        state.autolink_before.clear();
        let positions: Vec<_> = (state.archive_members.iter().zip(preceding.iter().flatten()))
            .map(|(member, &dylibs)| (member.data().as_ptr(), dylibs))
            .collect();
        let positions = std::cell::LazyCell::new(|| positions.into_iter().rev().collect::<FxHashMap<_, _>>());
        // The exporters are mapped beside the start of extraction, which
        // asks about them only once every member's definitions are numbered.
        let parsed = bald_par::Once::new();
        let first = bald_par::Once::new();
        let first_subtype = state.objects.first().map(|object| object.cpusubtype);
        let (dylibs, places, objects) = (&state.dylibs, &state.dylib_places, &mut state.objects);
        let prepare = |par: &bald_par::Par| -> Result<()> {
            let Some(preceding) = &preceding else { return Ok(()) };
            let (dylibs, places) = parse_preceding_dylibs(
                par,
                input_context,
                (dylibs, &[], first_subtype),
                &request,
                (preceding, Some(places), target_cputype),
                None,
            )?;
            let _ = first.set(parsed.get_or_init(|| dylibs).first_exporters(&places));
            Ok(())
        };
        let order = state.input_order.as_deref();
        let mut extract = |objects: &mut Vec<_>, members: Vec<ArchiveMember<'link>>, forced: &[usize]| {
            // Later calls get the members that are left.
            let left = (preceding.as_ref().filter(|all| all.len() != members.len()))
                .map(|_| members.iter().map(|member| positions[&member.data().as_ptr()]).collect::<Vec<_>>());
            let before = left.as_ref().or(preceding.as_ref());
            // A member is not loaded for a name a dylib before its archive exports.
            let shadowed = |member: usize, name: &[u8]| {
                loader_names.contains(name)
                    || bald_macho_driver_selection::shadow::hides(
                        first.get().and_then(|first: &FxHashMap<&[u8], usize>| first.get(name)).copied(),
                        before.and_then(|all| all.get(member)).copied(),
                    )
            };
            extract_archive_members_in(
                par,
                objects,
                (members, forced),
                request.options.why_load,
                request.options.demangle,
                &roots,
                (
                    (preceding.is_some() || !loader_names.is_empty())
                        .then_some(bald_macho_driver_archive::Shadow { prepare: &prepare, shadowed: &shadowed }),
                    order,
                ),
            )
        };
        let remaining = extract(objects, std::mem::take(&mut state.archive_members), &[])?;
        state.archive_members = load_overrides(par, objects, remaining, (order, ROUNDS), &mut extract)?;
        // The members just loaded may name libraries of their own. What
        // those archives or force-loaded objects add is then resolved too.
        let before =
            (state.objects.len(), state.archive_members.len(), state.bitcode.len(), state.bitcode_members.len());
        missing_autolinks.extend(autolink(&mut state)?);
        if before
            == (state.objects.len(), state.archive_members.len(), state.bitcode.len(), state.bitcode_members.len())
        {
            break;
        }
        explicit_members = before.1;
        if !positions.is_empty() {
            preceding_members = Some(
                state.archive_members[..explicit_members]
                    .iter()
                    .map(|member| positions[&member.data().as_ptr()])
                    .collect(),
            );
        }
    }
    phase("extract");
    drop_foreign_objects(&mut state.objects, arch, target_cputype, &mut foreign_objects);

    if state.objects.is_empty() && Arch::from_cputype(target_cputype).is_some() {
        state.objects.push(macho_input::MachoObject::empty(target_cputype));
    }
    loaded_objects(&state.objects);
    // Personality and FDE target checks walk every `__eh_frame`, so they run in parallel;
    // the ordered pass below still reports the first failure in its place.
    let frame_check = |object: &macho_input::MachoObject| {
        bald_macho_eh_prune::validate_personalities(object)?;
        bald_macho_eh_prune::implicit::validate_frame_targets(object)
    };
    let personality_failure = par.iter(&state.objects).position_first(|object| frame_check(object).is_err());
    let platform_version = match request.options.has_platform_version() {
        true => request.options.platform.version,
        false => (state.objects.iter().find_map(macho_input::MachoObject::build_version))
            .unwrap_or(request.options.platform.version),
    };
    let mut foreign_platforms = Vec::new();
    for (index, object) in state.objects.iter().enumerate() {
        if request.options.platform.variant.is_none_or(|variant| u32::from(object.platform) != variant.0)
            && let Err(error) = object.validate_platform(platform_version.0)
        {
            foreign_platforms.push(error);
            continue;
        }
        let target = request
            .options
            .platform
            .variant
            .filter(|variant| u32::from(object.platform) == variant.0)
            .unwrap_or(platform_version);
        let minimum = object.minimum_os(target.0)?;
        if minimum > target.1 {
            let version = |value: u32| format!("{}.{}.{}", value >> 16, value >> 8 & 255, value & 255);
            diagnostics.warn(format_args!(
                "{} has version {}, which is newer than target minimum of {}",
                object.name,
                version(minimum),
                version(target.1)
            ));
        }
        if personality_failure == Some(index) {
            frame_check(object)?;
        }
    }
    // -arch_errors_fatal: what ld64 would skip is an error instead.
    if request.options.arch_errors_fatal {
        let error = |error| bald_error::message(bald_error_core::ErrorKind::InvalidInput, error).into_anyhow();
        foreign_platforms.extend(foreign_objects.drain(..).map(error));
    }
    fail_on_all(foreign_platforms, diagnostics)?;
    if request.common.trace != 0 {
        trace_loaded_inputs(&state.objects, &state.dylibs).context("cannot write -t report")?;
    }

    // Only an explicit -dead_strip removes what a flat dylib finds here by name.
    if !request.options.dead_strip && state.objects.iter().any(|object| object.lto_generated) {
        bald_macho_flat_imports::keep(&mut state.objects, &flat_imports);
    }
    attach_copy_hashes(input_context, &mut state.objects);
    let mut lto_strong_references: Vec<_> = state.lto_strong_references.into_iter().collect();
    lto_strong_references.sort_unstable();
    Ok(LoadedInputs {
        loader_exports,
        loader_weak_exports,
        loader_thread_local_exports,
        lto_hidden_definitions: state.lto_hidden_definitions,
        lto_facts: state.lto_facts,
        lto_references: state.lto_references,
        paths: paths.into_iter().map(|(path, _, _, _)| path).collect(),
        duplicate_archives,
        hidden_archives: state.hidden_archives,
        objects: state.objects,
        dylib_paths: state.dylibs,
        target_cputype,
        target_subtype: target.1,
        dylib_places: state.dylib_places,
        lto_objects: state.lto_objects,
        lto_strong_references,
        lto_emitted: state.lto_emitted,
        missing_autolinks,
        foreign_objects,
    })
}

/// For each archive member, how many dylibs precede its archive on the
/// command line; None when no dylib precedes any archive, the usual case.
/// ld64 searches libraries in command-line order, so a dylib before an
/// archive keeps the archive's members from defining what the dylib does.
fn dylibs_preceding_members(loaded: &[LoadedInput<'_>]) -> Option<Vec<usize>> {
    let members = |input: &LoadedInput<'_>| match input {
        LoadedInput::Archive(members) => members.len(),
        LoadedInput::ObjcArchive(_, members) | LoadedInput::ArchiveBitcode { members, .. } => members.len(),
        LoadedInput::Object(_) | LoadedInput::Dylib(..) | LoadedInput::WholeArchive(_) | LoadedInput::Bitcode(..) => 0,
    };
    let first_dylib = (loaded.iter()).position(|input| matches!(input, LoadedInput::Dylib(..)))?;
    if !loaded[first_dylib..].iter().any(|input| members(input) != 0) {
        return None;
    }
    let mut dylibs = 0;
    let mut preceding = Vec::new();
    for input in loaded {
        dylibs += usize::from(matches!(input, LoadedInput::Dylib(..)));
        preceding.extend(std::iter::repeat_n(dylibs, members(input)));
    }
    Some(preceding)
}

/// A loaded dylib input: its path, kind, whether it is weak, and its bytes.
type LoadedDylib<'link> = (PathBuf, DylibKind, bool, &'link [u8]);

/// The dylibs preceding some archive, parsed, and how many of them are
/// inputs rather than libraries they re-export.
fn parse_preceding_dylibs<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    // The loaded dylibs, the archive members, and the first object's
    // subtype: the parts of the load state the map reads, so that it can
    // be built while extraction holds the objects.
    (dylibs, archive_members, first_subtype): (&[LoadedDylib<'link>], &[ArchiveMember<'link>], Option<i32>),
    request: &LoadRequest<'_, '_>,
    // What is known to come before each member. With `places`, the members can
    // be from archives that objects ask for.
    (preceding, places, target_cputype): (&[usize], Option<&Places>, i32),
    // The LTO roots, whose map keeps only the names members define or
    // these roots name. Native extraction asks only about names that
    // members a dylib precedes define, so it maps every export instead of
    // first collecting all of those names.
    extra_roots: Option<&[&[u8]]>,
) -> Result<(bald_macho_driver_dylibs::ParsedDylibs, Places)> {
    let last = preceding.iter().copied().max().unwrap_or(0);
    let (inputs, places) = match places {
        Some(places) if last > places.ends[0] => (dylibs, places.clone()),
        _ => (&dylibs[..last], Places::command(last)),
    };
    let needed = extra_roots.map(|extra_roots| {
        (archive_members.iter().zip(preceding))
            .filter(|&(_, &dylibs)| dylibs != 0)
            .flat_map(|(member, _)| member.defined_names())
            .chain(extra_roots.iter().copied())
    });
    let options = request.options;
    let parsed = bald_macho_driver_dylibs::parse_exports(
        par,
        bald_macho_driver_dylibs::DylibRequest {
            input_context,
            record_paths: false,
            missing: request.options.dependency_info.as_ref().map(|_| &request.options.dependency_misses),
            overrides: &options.dylib_files,
            inputs,
            places: &places,
            objects: &[],
            target_cputype,
            target_subtype: macho_target_cputype(options.arch, &[]).1.or(first_subtype),
            platform: options.platform.version.0,
            min_os: options.platform.version.1,
            export_patterns: &[],
            library_paths: &request.common.lib_dirs,
            framework_paths: &options.framework_dirs,
            no_default_search: options.no_default_search,
            syslibroot: &options.syslibroot,
            executable: None,
            runtime_paths: &[],
            flat_namespace: options.flat_namespace,
            reexports: request.reexports,
            app_extension_safe: options.app_extension_safe,
            implicit_dylibs: !options.no_implicit_dylibs && !options.flat_namespace,
            roots: &[],
        },
        needed,
    )?;
    Ok((parsed, places))
}

fn search<'a>(request: &'a LoadRequest<'_, '_>) -> Search<'a> {
    Search {
        missing: request.options.dependency_info.as_ref().map(|_| &request.options.dependency_misses),
        syslibroot: &request.options.syslibroot,
        dylibs_first: request.options.search_dylibs_first,
        archives_only: static_output(request) || request.options.preload,
        no_defaults: request.options.no_default_search,
        print: request.options.print_dylib_search,
    }
}

/// Resolve only `-hidden-l` inputs when applying visibility to a patch.
pub fn hidden_archives(context: &InputContext<'_>, request: &LoadRequest<'_, '_>) -> Result<Vec<PathBuf>> {
    let mut paths = Vec::with_capacity(request.options.hidden_inputs.len());
    if request.options.hidden_inputs.is_empty() {
        return Ok(paths);
    }
    let mut seen = FxHashSet::default();
    for (index, input) in request.common.inputs.iter().enumerate() {
        let path = resolve_input_path(context, request, &input.kind)?;
        if !request.options.hidden_inputs.contains(&index) {
            seen.insert(path);
        } else if seen.insert(path.clone()) {
            paths.push(path);
        }
    }
    Ok(paths)
}

fn resolve_input_path(
    input_context: &InputContext<'_>,
    request: &LoadRequest<'_, '_>,
    kind: &InputKind<'_>,
) -> Result<PathBuf> {
    match kind {
        InputKind::File(path) => Ok(PathBuf::from(path.as_ref())),
        InputKind::NativeFile(path) => Ok(path.clone()),
        InputKind::ScriptFile(file) => Ok(file.path.clone()),
        InputKind::Lib(name) => find_lib(input_context, name, &request.common.lib_dirs, &search(request))
            .ok_or_else(|| anyhow::anyhow!("library -l{name} not found")),
        InputKind::Framework(name) => {
            find_framework(input_context, name, &request.options.framework_dirs, &search(request))
                .ok_or_else(|| anyhow::anyhow!("framework {name} not found"))
        }
    }
}

enum ArchiveLoad {
    First { whole: bool },
    Repeated,
}

/// Read `paths`. Fails if any cannot be read or `missing` names inputs that
/// were not found, each before the path at its index.
fn load_resolved_inputs<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    (paths, missing): (&[InputPath], Vec<(usize, anyhow::Error)>),
    target: (i32, Option<i32>),
    (objc_load, arch_errors_fatal): (bool, bool),
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Result<Vec<LoadedInput<'link>>> {
    // Collection remains ordered: first definition wins and section layout
    // follows command-line order even though parsing happens in parallel.
    input_context.order_dependency_paths(paths.iter().map(|(path, _, _, _)| path.as_path()));
    // Keep the first archive under each resolved spelling. A later -force_load
    // cannot activate a member that the first occurrence left lazy. Identify
    // repeats before parsing so a skipped member cannot produce diagnostics.
    let repeats = if objc_load || paths.iter().any(|(_, whole, _, _)| *whole) {
        let mut seen = FxHashSet::default();
        paths.iter().map(|(path, _, _, _)| !seen.insert(path.as_os_str())).collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    // Warnings wait for the inputs before them, to come in command-line order.
    let warned = bald_par::Mutex::new(Vec::new());
    let failed = bald_par::Mutex::new(missing);
    let loaded = par_collect_ok(
        par,
        par.iter(paths).enumerate().map_par(|par, (index, (path, whole, weak, lazy))| {
            let held = diagnostics.held();
            let objc_load = objc_load && !is_compiler_runtime(path);
            let archive = if repeats.get(index) == Some(&true) {
                ArchiveLoad::Repeated
            } else {
                ArchiveLoad::First { whole: *whole }
            };
            let input = load_resolved_input(
                par,
                input_context,
                path,
                (archive, *weak),
                target,
                (objc_load, arch_errors_fatal),
                &held,
            );
            let messages = held.take_retained_diagnostics();
            if !messages.is_empty() {
                warned.with(|warned| warned.push((index, messages)));
            }
            let input = input.map(|input| if *lazy && !*whole { lazy_input(input, objc_load) } else { input });
            input.map_err(|error| {
                failed.with(|failed| failed.push((index, error)));
                anyhow::Error::msg(input_errors::LIMIT_REACHED)
            })
        }),
    );
    let mut warned = warned.into_inner();
    warned.sort_unstable_by_key(|&(index, _)| index);
    warned.into_iter().for_each(|(_, messages)| diagnostics.report(messages));
    let mut failed = failed.into_inner();
    // Stable: what was missing before a path precedes its own error.
    failed.sort_by_key(|&(index, _)| index);
    fail_on_all(failed.into_iter().map(|(_, error)| error).collect(), diagnostics)?;
    loaded
}

// --start-lib contributes lazy providers. Consume the input while it is
// still paired with its own path options, before ordered collection.
fn lazy_input(input: LoadedInput<'_>, objc_load: bool) -> LoadedInput<'_> {
    match input {
        LoadedInput::Object(object) if objc_load && bald_macho_driver_archive::has_objc_definitions(&object) => {
            LoadedInput::Object(object)
        }
        LoadedInput::Object(object) => LoadedInput::Archive(vec![ArchiveMember::Parsed(object)]),
        LoadedInput::Bitcode(name, data) => LoadedInput::ArchiveBitcode {
            source_order: vec![data.as_ptr() as usize],
            forced: Vec::new(),
            members: Vec::new(),
            bitcode: vec![(name, None, data)],
            whole: false,
        },
        other @ (LoadedInput::Dylib(..)
        | LoadedInput::Archive(_)
        | LoadedInput::WholeArchive(_)
        | LoadedInput::ObjcArchive(..)
        | LoadedInput::ArchiveBitcode { .. }) => other,
    }
}

fn load_resolved_input<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: &Path,
    (archive, weak): (ArchiveLoad, bool),
    (target_cputype, target_subtype): (i32, Option<i32>),
    flags @ (_, arch_errors_fatal): (bool, bool),
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Result<LoadedInput<'link>> {
    let data = mmap_input_meta(par, input_context, path)?.0;
    let name = bald_input_file_name::of_path(path);
    // ld64 and ld64.lld skip, warning, an input with no code for the target
    // (unless -arch_errors_fatal); its definitions are then missing.
    let skip = |message: String| -> Result<LoadedInput<'link>> {
        if arch_errors_fatal {
            return Err(bald_error::message(bald_error_core::ErrorKind::InvalidInput, message).into_anyhow());
        }
        diagnostics.warn(format_args!("{message}"));
        Ok(LoadedInput::Archive(Vec::new()))
    };
    let data = if is_fat(data) {
        match bald_macho_fat::select_slice(&name, data, target_cputype, target_subtype)? {
            Ok(slice) => slice,
            Err(message) => return skip(message),
        }
    } else {
        data
    };
    if bald_macho_read::is_macho_32(data)
        && let Some(bytes) = data.get(4..8)
        && let found = i32::from_le_bytes(bytes.try_into().unwrap())
        && (found != macho::CPU_TYPE_ARM || target_cputype != macho::CPU_TYPE_ARM)
    {
        let found = if found == 7 { "i386".to_owned() } else { bald_macho_fat::cputype_name(found) };
        let target = bald_macho_fat::cputype_name(target_cputype);
        return skip(format!(
            "{name} has architecture {found} which is incompatible with target architecture {target}"
        ));
    }

    if bald_llvm_lto::is_bitcode(data) {
        // libLTO aborts on a module for another architecture, so it is
        // skipped here as a native object for another architecture is.
        if let Some(found) =
            bald_llvm_irsymtab::target_triple(data).and_then(bald_macho_driver_archive::bitcode_cputype)
            && found != target_cputype
        {
            let found = bald_macho_fat::cputype_name(found);
            let target = bald_macho_fat::cputype_name(target_cputype);
            return skip(format!(
                "{name} has architecture {found} which is incompatible with target architecture {target}"
            ));
        }
        return Ok(LoadedInput::Bitcode(bald_input_file_name::of_path(path).into_owned(), data));
    }
    if bald_macho_dylib::is_tbd(data) {
        return Ok(LoadedInput::Dylib(path.to_path_buf(), DylibKind::Tbd, weak, data));
    }
    if matches!(bald_macho_read::filetype(data), macho::MH_DYLIB | macho::MH_DYLIB_STUB) {
        // ld64.lld leaves out a thin dylib for another architecture silently.
        if data.get(4..8).is_some_and(|b| i32::from_le_bytes(b.try_into().unwrap()) != target_cputype)
            && !arch_errors_fatal
        {
            return Ok(LoadedInput::Archive(Vec::new()));
        }
        return Ok(LoadedInput::Dylib(path.to_path_buf(), DylibKind::Binary, weak, data));
    }
    if data.starts_with(bald_ar::ARCHIVE_MAGIC) || data.starts_with(bald_ar::THIN_MAGIC) {
        let ArchiveLoad::First { whole } = archive else {
            // Renamed, either occurrence is an archive of its own.
            bald_input_cache_state::veto_rename(input_context.cache_recorder());
            return Ok(LoadedInput::Archive(Vec::new()));
        };
        return load_archive(par, input_context, path, data, whole, flags, Some(target_cputype), diagnostics);
    }

    Ok(LoadedInput::Object(
        macho_input::parse_bytes(bald_input_file_name::of_path(path).into_owned(), data)
            .map_err(bald_error_core::Error::into_anyhow)?,
    ))
}

fn partition_loaded_inputs<'link>(loaded: Vec<LoadedInput<'link>>) -> LoadedState<'link> {
    // Keep the existing fast path when eager objects precede all lazy archives.
    // Interleaved inputs need read-time selection, not a union of eager symbols.
    let mut lazy_seen = false;
    let interleaved = loaded.iter().any(|input| {
        let eager = match input {
            LoadedInput::Object(_) => true,
            LoadedInput::WholeArchive(objects) | LoadedInput::ObjcArchive(objects, _) => !objects.is_empty(),
            LoadedInput::Dylib(..) | LoadedInput::Archive(_) | LoadedInput::Bitcode(..) | LoadedInput::ArchiveBitcode { .. } => false,
        };
        let needed = lazy_seen && eager;
        lazy_seen |= matches!(input, LoadedInput::Archive(members) | LoadedInput::ObjcArchive(_, members) if !members.is_empty());
        needed
    });
    let mut state = LoadedState {
        input_order: (interleaved
            || loaded
                .iter()
                .any(|input| matches!(input, LoadedInput::Bitcode(..) | LoadedInput::ArchiveBitcode { .. })))
        .then(Default::default),
        objects: Vec::with_capacity(loaded.len()),
        ..LoadedState::default()
    };
    for input in loaded {
        add_loaded_input(&mut state, input);
    }
    state
}

fn add_loaded_input<'link>(state: &mut LoadedState<'link>, input: LoadedInput<'link>) {
    let position = state.next_input;
    state.next_input += 1;
    if state.input_order.is_none() && matches!(input, LoadedInput::Bitcode(..) | LoadedInput::ArchiveBitcode { .. }) {
        state.input_order = Some(Box::new(
            state
                .objects
                .iter()
                .enumerate()
                .map(|(index, object)| (object.data.as_ptr() as usize, (0, index)))
                .collect(),
        ));
    }
    if let Some(order) = &mut state.input_order {
        // A single file is its input's only member.
        let mut note = |data: &[u8]| {
            order.entry(data.as_ptr() as usize).or_insert((position, 0));
        };
        let member_data = |member: &ArchiveMember<'link>| match member {
            ArchiveMember::Lazy { data, .. } => *data,
            ArchiveMember::Parsed(object) => object.data,
        };
        match &input {
            LoadedInput::Object(object) => note(object.data),
            LoadedInput::Bitcode(_, data) => note(data),
            LoadedInput::ArchiveBitcode { source_order, .. } => {
                for (index, &address) in source_order.iter().enumerate() {
                    order.entry(address).or_insert((position, index));
                }
            }
            // Members rank by their place in the archive, not their address:
            // a thin archive's members are separate maps, at addresses that
            // vary from run to run.
            LoadedInput::Archive(members) => {
                for (index, member) in members.iter().enumerate() {
                    order.entry(member_data(member).as_ptr() as usize).or_insert((position, index));
                }
            }
            LoadedInput::WholeArchive(objects) => {
                for (index, object) in objects.iter().enumerate() {
                    order.entry(object.data.as_ptr() as usize).or_insert((position, index));
                }
            }
            LoadedInput::ObjcArchive(objects, members) => {
                for (index, data) in objects.iter().map(|o| o.data).chain(members.iter().map(member_data)).enumerate() {
                    let address = data.as_ptr() as usize;
                    order.entry(address).or_insert((position, index));
                }
            }
            LoadedInput::Dylib(_, _, _, data) => note(data),
        }
    }
    match input {
        LoadedInput::Object(object) => state.objects.push(object),
        LoadedInput::Dylib(path, kind, weak, data) => {
            state.dylibs.push((path, kind, weak, data));
        }
        LoadedInput::Bitcode(name, data) => state.bitcode.push(NativeInput::named(data, name)),
        LoadedInput::ArchiveBitcode { forced, members, bitcode, whole, .. } => {
            state.objects.extend(forced);
            state.archive_members.extend(members);
            if whole {
                state.bitcode.extend(
                    bitcode
                        .into_iter()
                        .map(|(name, identifier, data)| NativeInput::named(data, name).with_identifier(identifier)),
                );
            } else {
                state.bitcode_members.extend(bitcode.into_iter().map(|(name, identifier, data)| {
                    (name.clone(), NativeInput::named(data, name).with_identifier(identifier))
                }));
            }
        }
        LoadedInput::Archive(members) => state.archive_members.extend(members),
        LoadedInput::WholeArchive(members) => state.objects.extend(members),
        LoadedInput::ObjcArchive(objc, rest) => {
            state.objects.extend(objc);
            state.archive_members.extend(rest);
        }
    }
}

/// Libraries named by inputs' `LC_LINKER_OPTION`s, as ld64 loads them:
/// dylibs, and static archives such as Swift's compatibility libraries,
/// whose members then join archive selection. Members loaded from an archive
/// can name further libraries, so this runs again after extraction.
fn add_autolinked_libraries<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    state: &mut LoadedState<'link>,
    request: &LoadRequest<'_, '_>,
    paths: &[InputPath],
    target: (i32, Option<i32>),
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Result<Vec<String>> {
    // Every command-line input, archives too: as in ld64, a library already
    // loaded is not loaded again, which for one loaded whole (as
    // `-force_load_swift_libs` loads `-lswift*`) would define it all twice.
    let mut seen = std::mem::take(&mut state.autolink_seen);
    if seen.is_empty() {
        seen.extend(paths.iter().map(|(path, _, _, _)| path.clone()));
    }
    // Only loaded objects count: an archive member no link needs names nothing.
    let mut done = std::mem::take(&mut state.autolink_done);
    let mut options = |objects: &[macho_input::MachoObject<'link>]| -> Vec<Vec<String>> {
        let options = objects.iter().flat_map(|object| &object.linker_options);
        options.filter(|&option| !done.contains(option) && done.insert(option.clone())).cloned().collect()
    };
    let mut wanted = options(&state.objects);
    wanted.extend(std::mem::take(&mut state.extra_linker_options));
    let skip = |name: &str| (request.options.ignore_auto_link_options.iter()).any(|n| n == name);
    let mut missing = Vec::new();
    let old_dylibs = state.dylibs.len();
    while !wanted.is_empty() && !request.options.ignore_auto_link {
        let objects = state.objects.len();
<<<<<<< HEAD
        for option in std::mem::take(&mut wanted) {
            let (asked, unknown) = bald_macho_autolink::requests(&option);
            for asked in asked {
                let (name, framework) = match asked {
                    Asked::Library(name) => (name, false),
                    Asked::Framework(name) => (name, true),
                };
                if skip(name) {
                    continue;
                }
                let resolved = if framework {
                    let dirs = &request.options.framework_dirs;
                    find_framework(input_context, name, dirs, &search(request))
                } else {
                    find_lib(input_context, name, &request.common.lib_dirs, &search(request))
                };
                let Some(path) = resolved else {
                    let spelled = if framework { "framework" } else { "library" };
                    missing.push(format!(
                        "auto-linked {spelled} not found for {}",
                        if framework { format!("-framework {name}") } else { format!("-l{name}") }
                    ));
                    continue;
                };
                if !seen.insert(path.clone()) {
                    // Renamed, an archive given directly is no longer this one.
                    if path.extension().is_some_and(|extension| extension == "a") {
                        bald_input_cache_state::veto_rename(input_context.cache_recorder());
                    }
                    continue;
                }
                // -force_load_swift_libs: lld loads `-lswift*` archives whole.
                let whole = !framework && request.options.force_load_swift_libs && name.starts_with("swift");
                let fatal = request.options.arch_errors_fatal;
                let loaded = load_resolved_input(
                    par,
                    input_context,
                    &path,
                    (ArchiveLoad::First { whole }, false),
                    target,
                    (false, fatal),
                    diagnostics,
                )?;
                if static_output(request) && !keep_static_input(&loaded, diagnostics) {
                    continue;
                }
                if matches!(&loaded, LoadedInput::Dylib(..)) {
                    dylib_options.insert(path, (!framework, name.to_owned()));
                }
                add_loaded_input(state, loaded);
            }
            // As ld64, warn of any other option (a dropped -weak_framework links strong).
            if unknown {
                diagnostics.warn(format_args!("unknown linker option ignored: '{}'", option.join(" ")));
            }
=======
        for (library, name) in autolinked_names(&std::mem::take(&mut wanted), diagnostics) {
            if skip(&name) {
                continue;
            }
            let resolved = if library {
                find_lib(input_context, &name, &request.common.lib_dirs, &search(request))
            } else {
                find_framework(input_context, &name, &request.options.framework_dirs, &search(request))
            };
            let Some(path) = resolved else {
                missing.push(if library {
                    format!("auto-linked library not found for -l{name}")
                } else {
                    format!("auto-linked framework not found for -framework {name}")
                });
                continue;
            };
            if !seen.insert(path.clone()) {
                // Renamed, an archive given directly is no longer this one.
                if path.extension().is_some_and(|extension| extension == "a") {
                    bald_input_cache_state::veto_rename(input_context.cache_recorder());
                }
                continue;
            }
            // -force_load_swift_libs: lld loads `-lswift*` archives whole.
            let whole = library && request.options.force_load_swift_libs && name.starts_with("swift");
            let fatal = request.options.arch_errors_fatal;
            let loaded = load_resolved_input(
                par,
                input_context,
                &path,
                (ArchiveLoad::First { whole }, false),
                target,
                (false, fatal),
                diagnostics,
            )?;
            if static_output(request) && !keep_static_input(&loaded, diagnostics) {
                continue;
            }
            let (members, place) = (state.archive_members.len(), state.dylib_places.next());
            if matches!(&loaded, LoadedInput::Dylib(..)) {
                state.dylib_places.inputs.push(place);
                state.autolink_options.insert(path, (library, name));
            }
            add_loaded_input(state, loaded);
            state.autolink_before.extend(std::iter::repeat_n(place, state.archive_members.len() - members));
>>>>>>> origin/main
        }
        state.dylib_places.end_round();
        wanted = options(&state.objects[objects..]);
    }
    // The first round is that of the command's own objects, even if they ask
    // for nothing.
    if state.dylib_places.ends.len() == 1 {
        state.dylib_places.end_round();
    }
    // Load commands go by these names over all rounds.
    if state.dylibs.len() != old_dylibs {
        let options = &state.autolink_options;
        let command = state.dylib_places.ends[0];
        let mut later: Vec<_> = state.dylibs.drain(command..).zip(state.dylib_places.inputs.drain(command..)).collect();
        later.sort_by(|(a, _), (b, _)| options[&a.0].cmp(&options[&b.0]));
        for (dylib, place) in later {
            state.dylibs.push(dylib);
            state.dylib_places.inputs.push(place);
        }
    }
    state.autolink_seen = seen;
    state.autolink_done = done;
    Ok(missing)
}

fn archive_link_roots<'a>(
    entries: &'a [String],
    init: Option<&'a str>,
    aliases: &'a [(String, String)],
) -> Vec<&'a [u8]> {
    let mut roots: Vec<&[u8]> = entries.iter().map(|entry| entry.as_bytes()).collect();
    roots.extend(init.map(str::as_bytes));
    roots.extend(aliases.iter().map(|(real, _)| real.as_bytes()));
    roots
}

/// Only ordinary native data copies participate; other writers keep eager hashes.
pub fn enable_copy_hashes(context: &InputContext<'_>, ordinary: bool) {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) && ordinary {
        context.cache_recorder().enable_copy_hash();
    }
}
fn attach_copy_hashes<'link>(context: &InputContext<'link>, objects: &mut [macho_input::MachoObject<'link>]) {
    let Some(slot) = context.cache_recorder().copy_hashes() else {
        return;
    };
    let plans = slot.get_or_init(|| {
        context.cache_read().with_recorded_inputs(|notes| {
            bald_input_copy_hash::Plans::new(notes.iter().filter_map(|note| note.content_hash.plan()))
        })
    });
    if plans.is_empty() {
        return;
    }
    for object in objects {
        object.copy_hashes = Some(plans);
    }
}

/// Report the completed route only when the caller explicitly requested stats.
pub fn report_copy_hashes(context: &InputContext<'_>, stats: bool) {
    if !stats {
        return;
    }
    let bytes = context
        .cache_recorder()
        .copy_hashes()
        .and_then(|slot| slot.get())
        .map_or(0, bald_input_copy_hash::Plans::copied_bytes);
    if bytes != 0 {
        let _ = writeln!(std::io::stderr(), "bald: input-copy-hash: {bytes} data bytes hashed alongside signing");
    }
}

fn static_output(request: &LoadRequest<'_, '_>) -> bool {
    request.options.static_executable
        && !request.common.shared
        && !request.options.bundle
        && !request.common.relocatable
}
fn keep_static_input(input: &LoadedInput<'_>, diagnostics: &bald_args_diagnostics::Diagnostics) -> bool {
    if let LoadedInput::Dylib(path, _, _, _) = input {
        diagnostics.warn(format_args!("ignoring unexpected dylib {} in static executable", path.display()));
        false
    } else {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lazy_conversion_preserves_empty_archives_and_source_order() {
        let empty = LoadedInput::Archive(Vec::new());
        assert!(matches!(lazy_input(empty, false), LoadedInput::Archive(members) if members.is_empty()));
        let data = b"bitcode";
        let input = LoadedInput::Bitcode("a.bc".into(), data);
        let LoadedInput::ArchiveBitcode { source_order, bitcode, whole, .. } = lazy_input(input, false) else {
            panic!("expected a lazy bitcode archive")
        };
        assert!(!whole);
        assert_eq!(source_order, [data.as_ptr() as usize]);
        assert_eq!(bitcode[0].0, "a.bc");
        assert_eq!(bitcode[0].2, data);
    }
}
