use anyhow::{Context, Result, bail};
use bald_args_common::InputKind;
use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_UNKNOWN};
use bald_error::implementation::anyhow_context_message as ctx;
use bald_input_format::{DefinitionOrigin, definition_origin};
use bald_input_load::{InputContext, mmap_input};
use bald_input_storage::CompactArena;
use bald_pe_definition::parse_module_definition;
use bald_pe_definition_types::ModuleDefinition;
use bald_pe_driver_directives as directives;
use bald_pe_driver_entry::{EntryDriver, I386Entry, crt_startup, infer_subsystem, main_definitions, mangled_entry};
use bald_pe_driver_extract::{Fallbacks, add_next_pe_default_libraries, extract_coff_inputs, stdcall};
use bald_pe_driver_inputs::{self as inputs, InputMode};
use bald_pe_driver_lto::lto;
use bald_pe_driver_msvc as msvc;
use bald_pe_driver_paths::{DefaultLibraryCache, load_unique_inputs};
use bald_pe_driver_types::{LinkRequest, LoadedInputs};
use bald_pe_extract_types::{
    COMPACT_INPUT_ARENA_BLOCK, COMPACT_INPUT_ARENA_MIN_FILES, CompletedExtraction, ExportRoots, ExtractionCache,
    MemberRewrite,
};
use bald_pe_library_machine::{archived_bitcode_machine, bitcode_machine, coff_data_machine};
use bald_pe_write_plan::{SUBSYSTEM_CONSOLE, SUBSYSTEM_GUI};
use std::sync::Arc;
/// Load `request`'s inputs, and look at the objects' types meanwhile.
pub fn load<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    implicit_ltcg: bool,
) -> Result<(LoadedInputs<'link>, Option<CompactArena<'link>>)> {
    // A retry that patches the last link's output merges no types.
    let wanted = request.options.pdb.is_some() && !request.retry_archive_selection;
    let load = |queue| load_objects(par, input_context, request, timer, implicit_ltcg, queue);
    let (loaded, type_facts) = bald_pdb_type_facts::ahead::beside(wanted, load);
    loaded.map(|(loaded, arena)| (LoadedInputs { type_facts, ..loaded }, arena))
}

fn load_objects<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    implicit_ltcg: bool,
    types_ahead: Option<Arc<bald_pdb_type_facts::ahead::Queue<'link>>>,
) -> Result<(LoadedInputs<'link>, Option<CompactArena<'link>>)> {
    timer.phase("pe-init");
    let LinkRequest { common, options: pe_args, undefined, require_defined, wrap, defsyms, defsym_aliases, .. } =
        *request;
    let inputs = common.inputs.as_slice();
    let dll = common.shared;
    let requested_entry = common.entry.text();
    let lld = request.lld();
    let gnu = !lld;
    let mut search_dirs = bald_pe_driver_search::search_dirs(inputs, input_context, pe_args, &common.lib_dirs);
    let lib_dirs =
        bald_pe_driver_paths::backslash_dirs(&mut search_dirs, pe_args.lld_link, input_context.cache_recorder());
    let overlay = bald_pe_driver_paths::overlay::read(par, input_context, pe_args.vfs_overlay.as_deref())?;
    if pe_args.print_search_paths {
        bald_pe_driver_search::print_search_paths(lib_dirs)?;
    }
    let mut warnings = Vec::new();
    if let Some(message) = request.side_output_conflict() {
        bail!("{message}");
    }
    anyhow::ensure!(dll || !pe_args.entry.omitted(), "/noentry must be specified with /dll");
    let wdm = pe_args.driver_wdm && pe_args.lld_link;
    let msvc_entries = pe_args.lld_link && !pe_args.lld_mingw;
    let driver = match (request.ld_lld, pe_args.lld_link) {
        (true, _) => EntryDriver::LdLld,
        (_, true) => EntryDriver::LldLink,
        _ => EntryDriver::Gnu,
    };
    let decorate = |name: &str, defaulted: bool| {
        match (defaulted, dll) {
            (false, _) => I386Entry::Explicit(name),
            (true, false) => I386Entry::Startup(name),
            (true, true) => I386Entry::DllStartup { msvc: msvc_entries },
        }
        .decorate(driver)
    };
    let default_entry = match (dll, msvc_entries, wdm) {
        (true, false, _) => "DllMainCRTStartup",
        (true, true, _) => "_DllMainCRTStartup",
        (_, _, true) => "_NtProcessStartup",
        _ => "mainCRTStartup",
    };
    let mut defaulted_entry = !common.entry.requested() && (requested_entry == "_start" || requested_entry == "start");
    let mut requested_entry = requested_entry.to_owned();
    let mut directive_entries = rustc_hash::FxHashSet::default();
    let mut settings;
    let mut entry = match (pe_args.entry.omitted(), defaulted_entry) {
        (true, _) => String::new(),
        (_, true) => default_entry.to_owned(),
        _ => requested_entry.clone(),
    };
    let error_limit = (request.diagnostics.error_limit(), gnu || request.ld_lld || pe_args.lld_mingw);
    let mut paths: Vec<std::path::PathBuf> = Vec::new();
    let mut modes = Vec::new();
    let mut missing_libraries = Vec::new();
    let mut module_definition: Option<ModuleDefinition> = None;
    let mut def_data = None;
    let mut definition_inputs = rustc_hash::FxHashSet::default();
    let mut definition_ranges = Vec::new();
    let mut import_definitions = Vec::new();
    let is_file = inputs::file_probe(par, inputs, overlay.is_none(), input_context.cache_recorder());
    let search = bald_pe_driver_search::Search { gnu, pe_args, lib_dirs, overlay: overlay.as_ref(), input_context };
    for input in inputs {
        match &input.kind {
            kind @ (InputKind::File(_) | InputKind::ScriptFile(_) | InputKind::NativeFile(_)) => {
                let mut path = match kind {
                    InputKind::File(path) => std::path::PathBuf::from(path.as_ref()),
                    InputKind::ScriptFile(file) => file.path.clone(),
                    InputKind::NativeFile(path) => path.clone(),
                    InputKind::Lib(_) | InputKind::Framework(_) => unreachable!(),
                };
                let obj = lld // `./main` is `main.obj` too (LLD #35850)
                    && path.file_name().is_some_and(|name| !name.as_encoded_bytes().contains(&b'.'));
                if overlay.is_none()
                    && (gnu || !path.is_absolute() || obj)
                    && (pe_args.lld_link
                        || request.ld_lld
                        || (path.extension()).is_some_and(|ext| ext.eq_ignore_ascii_case("lib")))
                    && !is_file(&path)
                    && let Some(found) = std::iter::once(std::path::Path::new(""))
                        .chain(lib_dirs.iter().map(std::path::PathBuf::as_path))
                        .find_map(|dir| {
                            let mut found = dir.join(&path).into_os_string();
                            (is_file(found.as_ref())
                                || obj && {
                                    found.push(".obj");
                                    is_file(found.as_ref())
                                })
                            .then_some(found)
                        })
                {
                    path = found.into();
                }
                if let Some(overlay) = &overlay {
                    path = bald_pe_driver_paths::overlay::find_file(
                        &path,
                        lib_dirs,
                        overlay,
                        input_context.cache_recorder(),
                    );
                }
                if !input.binary
                    && let Some(origin) = definition_origin(&pe_args.definitions, &path)
                {
                    // lld-link reads a module definition only through /DEF:.
                    if origin == DefinitionOrigin::Positional
                        && pe_args.lld_link
                        && !pe_args.native_msvc
                        && !pe_args.lld_mingw
                    {
                        bail!("{}: unknown file type", path.display());
                    }
                    // rustc's per-link copy is in the arguments' identity by
                    // its contents, and gone before the next link: no note.
                    let data = if !gnu && overlay.is_none() && pe_args.hashed_files.contains(&path) {
                        bald_input_load::mmap_host_input(par, input_context, &path)
                    } else {
                        mmap_input(par, input_context, &path)
                    }
                    .map_err(|e| ctx(e, format!("cannot read module-definition file {}", path.display())))?;
                    def_data = Some(data);
                    let mut next = parse_module_definition(&path.display().to_string(), data, gnu)?;
                    warnings.extend(std::mem::take(&mut next.warnings).into_iter().map(Into::into));
                    if gnu {
                        bald_pe_dll_import::deferred::record(&mut import_definitions, &path, &next.imports);
                        let start = module_definition.as_ref().map_or(0, |d| d.exports.len());
                        definition_ranges.push((path.clone(), start..start + next.exports.len()));
                        definition_inputs.insert(path.clone());
                        paths.push(path);
                        modes.push(inputs::mode(input, pe_args.whole_archive_all));
                    }
                    merge_definition(&mut module_definition, next, origin, gnu);
                } else {
                    paths.push(path);
                    modes.push(inputs::mode(input, pe_args.whole_archive_all));
                }
            }
            InputKind::Framework(name) => {
                bail!("-framework {name} is a Mach-O option, but this is a PE link")
            }
            InputKind::Lib(name) => match search.find_library(input, name, &mut warnings) {
                Ok(path) => {
                    paths.push(path);
                    modes.push(inputs::mode(input, pe_args.whole_archive_all));
                }
                Err(error) => missing_libraries.push(format!("{error:#}")),
            },
        }
    }
    if !missing_libraries.is_empty() {
        bail!("{}", bald_pe_locations::limited(missing_libraries, error_limit));
    }
    let compact_arena = (paths.len() >= COMPACT_INPUT_ARENA_MIN_FILES && rayon::current_num_threads() > 1)
        .then(|| {
            CompactArena::install_current_pool_with_block::<COMPACT_INPUT_ARENA_BLOCK>(par, input_context.storage())
        })
        .flatten();
    if pe_args.pdb.is_some() {
        input_context.read_medium_windows_inputs();
    }
    timer.phase("pe-inputs");
    if input_context.cache_recorder().is_enabled() {
        for path in pe_args.manifest_inputs.iter().chain(&pe_args.stub).chain(&pe_args.section_layout) {
            mmap_input(par, input_context, path)?;
        }
        let noted = bald_relink_args::noted(&pe_args.natvis, &pe_args.hashed_files);
        for path in pe_args.pdb_streams.iter().map(|(_, path)| path).chain(noted) {
            // The link warns and goes on without one it cannot read, but a
            // later link may find it.
            if mmap_input(par, input_context, path).is_err() {
                bald_input_cache_state::note_miss(input_context.cache_recorder(), path);
            }
        }
    }
    let load = |par: &_| load_unique_inputs(par, &paths, |par, path| mmap_input(par, input_context, path));
    let (staged, ()) = par.join(load, |_| input_context.note_dependency_inputs(paths.iter().map(|path| &**path)));
    let staged = staged.map_err(|error| inputs::unopened(error, &paths, input_context, error_limit))?;
    pe_args.entry.validate_name().map_err(anyhow::Error::msg)?;
    let mut datas = staged.data;
    if !definition_inputs.is_empty() {
        for (path, data) in paths.iter().zip(&mut datas) {
            if definition_inputs.contains(path) {
                // Keep a DEF event without object machine or lazy providers.
                *data = b"!<arch>\n";
            }
        }
    }
    let same_bytes = if lld {
        inputs::deduplicate_objects(par, &mut paths, &mut datas, &mut modes, &staged.duplicates)
    } else {
        Default::default()
    };
    let implicit_assignments = if gnu {
        bald_pe_driver_paths::scripts::expand(par, &mut paths, &mut datas, &mut modes, lib_dirs, input_context)?
    } else {
        Vec::new()
    };
    bald_pe_driver_paths::binary::prepare(&paths, &mut datas, &modes, pe_args.machine, input_context)?;
    let mut object_paths = Vec::with_capacity(paths.len());
    let mut object_datas = Vec::with_capacity(datas.len());
    let mut object_modes = Vec::with_capacity(datas.len());
    let mut seen_archives = rustc_hash::FxHashMap::default();
    let mut dlls = Vec::new();
    let mut direct_dll_paths = rustc_hash::FxHashSet::default();
    let mut type_server_inputs = Vec::new();
    let mut dll_cdecl = rustc_hash::FxHashSet::default();
    let mut resource_paths = Vec::new();
    let import_order = (!import_definitions.is_empty()).then(|| paths.clone());
    let response_paths = pe_args
        .full_path_rsp
        .as_ref()
        .map(|_| bald_pe_driver_types::response_inputs(&paths, &datas, modes.iter().map(|mode| mode.whole)));
    let unchecked = !lld || implicit_ltcg || pe_args.msvc_c2;
    let mut thin_checks =
        bald_pe_thin_inputs::detect_thin_inputs(par, input_context, request, unchecked, &paths, &datas).into_iter();
    for ((path, data), mode) in paths.into_iter().zip(datas).zip(modes) {
        let thin_check = thin_checks.next().unwrap_or(Ok(()));
        if pe_args.lld_link && data.starts_with(b"Microsoft C/C++ MSF 7.00") {
            if let Ok(guid) = bald_pdb_type_server::type_server::Server::read_guid(par, data) {
                type_server_inputs.push((guid, path));
            }
        } else if coff::is_resource(data) {
            // CMake/windres also names COFF objects `.res`; only resource magic selects conversion.
            resource_paths.push((path, data));
        } else if (!pe_args.lld_link || pe_args.lld_mingw) && bald_pe_dll_import::is_dll(data) {
            // GNU reads direct DLL providers after ordinary archives, and repeated DLLs add nothing;
            // LLD reads each in its place.
            let imports = bald_pe_dll_import::import_library_for(data, pe_args.machine)
                .map_err(|e| ctx(e, format!("cannot import from {}", path.display())))?;
            if let Some(imports) = imports
                && (lld || !dlls.iter().any(|(name, _, _)| *name == imports.name))
            {
                // i386's undecorated exports, which a stdcall or fastcall reference may import.
                dll_cdecl.extend(
                    imports
                        .exports
                        .iter()
                        .filter(|name| !name.contains(&b'@'))
                        .map(|name| [b"_".as_slice(), name.as_slice()].concat()),
                );
                let archive = input_context.storage().retain(imports.archive).as_slice();
                if lld {
                    direct_dll_paths.insert(bald_input_file_name::of_path(&path).into_owned());
                    object_paths.push(path);
                    object_datas.push(archive);
                    object_modes.push(InputMode::default());
                } else {
                    dlls.push((imports.name, path, archive));
                }
            }
        } else {
            // GNU archive occurrences are distinct scan events.
            if lld && coff_archive::is_archive(data) {
                thin_check?;
                let key = (data.as_ptr() as usize, data.len());
                if let Some(&first) = seen_archives.get(&key) {
                    // `x.lib /WHOLEARCHIVE:x.lib` links x.lib whole.
                    let first: &mut InputMode = &mut object_modes[first];
                    first.whole |= mode.whole;
                    continue;
                }
                seen_archives.insert(key, object_paths.len());
            }
            object_paths.push(path);
            object_datas.push(data);
            object_modes.push(mode);
        }
    }
    if let Some(order) = import_order {
        let machine = (pe_args.machine)
            .or_else(|| object_datas.iter().find_map(|data| coff_data_machine(data)))
            .unwrap_or(bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
        bald_pe_dll_import::deferred::definitions(par, &mut dlls, &import_definitions, &order, machine, |bytes| {
            input_context.storage().retain(bytes).as_slice()
        })?;
    }
    if gnu {
        dlls.reverse();
    }
    for (_, path, archive) in dlls {
        direct_dll_paths.insert(bald_input_file_name::of_path(&path).into_owned());
        object_paths.push(path);
        object_datas.push(archive);
        object_modes.push(InputMode::default());
    }
    (paths, datas) = (object_paths, object_datas);
    let mut default_libraries = DefaultLibraryCache::with_overlay(overlay);
    default_libraries.mingw = !pe_args.lld_link || pe_args.lld_mingw;
    default_libraries.mark_inputs(&paths, &datas, &object_modes);
    let definition = def_data.zip(module_definition.as_ref());
    let staged = (&mut paths, &mut datas, &mut object_modes, &mut default_libraries);
    let phase = &mut |name| timer.phase(name);
    let ltcg = msvc::prepare((par, input_context), request, lib_dirs, definition, staged, implicit_ltcg, phase)?;
    let msvc_weak = pe_args.msvc_weak_defaults(ltcg.direct);
    let first = |is: fn(&[u8]) -> bool| datas.iter().filter(|d| is(d)).find_map(|d| coff_data_machine(d));
    // Bitcode names its machine too: i386 decorates --wrap names, the entry and helpers.
    let machine = (pe_args.machine)
        .or_else(|| first(bald_coff::is_coff))
        .or_else(|| datas.iter().find_map(|data| bitcode_machine(data)))
        .or_else(|| first(coff_archive::is_archive))
        .or_else(|| datas.iter().find_map(|data| archived_bitcode_machine(data)));
    let mut i386 = machine == Some(bald_coff_types::IMAGE_FILE_MACHINE_I386);
    let gnu_underscore = gnu && pe_args.leading_underscore == Some(true);
    let mut prefix = i386 || gnu_underscore;
    if gnu_underscore && !i386 && defaulted_entry && !pe_args.entry.omitted() {
        entry.insert(0, '_');
    }
    if i386 && !pe_args.entry.omitted() {
        entry = decorate(&entry, defaulted_entry);
    }
    let mut scan_groups = Default::default();
    let mut archive_origins = Default::default();
    let (mut lazy, mut whole_imports) = inputs::expand_whole_archives(
        par,
        &mut paths,
        &mut datas,
        object_modes,
        (&mut archive_origins, &mut scan_groups, &mut default_libraries.whole_bitcode),
        &mut resource_paths,
        |path| {
            mmap_input(par, input_context, path)
                .map_err(|e| ctx(e, format!("cannot read thin archive member {}", path.display())))
        },
    )?;
    let eager_exports = bald_pe_auto_export::filter::eager_members(&paths, lld);
    let wrapping: Option<&'link MemberRewrite<'link>> =
        (!wrap.is_empty() || !defsym_aliases.is_empty() && !lld).then(|| {
            let renames = bald_pe_command_symbols::Renames::new(wrap, i386, lld, defsym_aliases);
            let definitions = lld.then(|| bald_pe_command_symbols::redirect::wrapped_definitions(wrap, i386));
            let storage = input_context.storage();
            // SAFETY: metadata teardown drops owned containers without reading borrowed input.
            let rewrite: &'link MemberRewrite<'link> = unsafe {
                storage.retain_borrowed(move |data: &'link [u8]| {
                    let redirected = (definitions.as_ref())
                        .and_then(|wrapped| bald_pe_command_symbols::redirect::redirect_definitions(data, wrapped))
                        .map(|bytes| storage.retain(bytes).as_slice());
                    renames
                        .rewrite(redirected.unwrap_or(data))
                        .map(|bytes| storage.retain(bytes).as_slice())
                        .or(redirected)
                })
            };
            rewrite
        });
    let mut late_wrapping = if lld {
        wrapping.map(|rewrite| bald_pe_driver_extract::wrapping::Stage::new(rewrite, wrap, i386))
    } else {
        None
    };
    let wrapping = if late_wrapping.is_some() { None } else { wrapping };
    let rewriter = |member: bool| -> Option<&'link MemberRewrite<'link>> {
        if !pe_args.fat_lto_objects && pe_args.discard_sections.is_empty() {
            return wrapping;
        }
        let (storage, fat_lto) = (input_context.storage(), pe_args.fat_lto_objects);
        let discard_sections = pe_args.discard_sections.clone();
        Some(unsafe {
            storage.retain_borrowed(move |data: &'link [u8]| {
                let wrapped = wrapping.and_then(|wrap| wrap(data));
                let data = wrapped.unwrap_or(data);
                if fat_lto && let Some(bitcode) = bald_pe_driver_lto::fat_lto_bitcode(data) {
                    return Some(bitcode);
                }
                bald_pe_command_symbols::discard::rewrite(data, &discard_sections, member)
                    .map(|bytes| storage.retain(bytes).as_slice())
                    .or(wrapped)
            })
        })
    };
    let rewrite_member = rewriter(true);
    if let Some(rewrite) = rewriter(false) {
        for data in &mut datas {
            if coff::is_coff(data)
                && let Some(renamed) = rewrite(data)
            {
                *data = renamed;
            }
        }
    }
    let mut lto = lto::Lto::new(
        input_context,
        pe_args.lto_library.clone(),
        (pe_args.lto_cache.clone(), pe_args.lto_tuning.clone()),
        &common.llvm_options,
        pe_args.lto_adapter.clone(),
        (
            !pe_args.lld_link || pe_args.lld_mingw,
            request.allow_multiple_definitions(),
            request.diagnose_duplicate_weak(),
            msvc_weak,
        ),
    )
    .with_gnu_comdats(gnu)
    .with_inputs(&datas, std::mem::take(&mut default_libraries.whole_bitcode))
    .with_wrap(wrap, i386)
    .with_output(request.output());
    inputs::unique_whole_imports(
        &mut whole_imports,
        (request.allow_multiple_definitions(), pe_args.force_multiple || request.noinhibit_exec),
        &mut warnings,
    )?;
    let mut command_directives = pe_args.directives.iter().cloned().chain(ltcg.defaults).collect::<Vec<_>>();
    if pe_args.lld_link && pe_args.entry.omitted() && common.entry.requested() {
        let root = if i386 {
            I386Entry::Explicit(common.entry.text()).decorate(EntryDriver::LldLink)
        } else {
            common.entry.text().to_owned()
        };
        command_directives.push(DirectiveOption::Include.spell_str(&root));
    }
    // Kept, but no references: those would load what earlier libraries define.
    let mut whole_roots = Vec::new();
    for import in whole_imports.iter().filter(|_| !request.gc_sections) {
        whole_roots.push([b"__imp_", &import.name[..]].concat());
        if import.import_type == coff_archive::IMPORT_TYPE_CODE {
            whole_roots.push(import.name.to_vec());
        }
    }
    let mut optional_directives = Vec::new();
    append_definition_directives(&mut command_directives, module_definition.as_ref());
    let mut late_includes = Vec::new();
    if !pe_args.delay_load.is_empty() && !ltcg.direct {
        let helper = if i386 { "___delayLoadHelper2@8" } else { "__delayLoadHelper2" };
        command_directives.push(DirectiveOption::Include.spell_str(helper));
    }
    let script_requests = request.script_requests(&implicit_assignments, gnu);
    let optional_start = command_directives.len();
    for (name, object) in inputs::driver_optional_includes(
        par,
        (lld, pe_args.auto_import.unwrap_or(true)),
        &pe_args.include_optional,
        undefined.iter().map(|name| name.as_bytes()).chain(script_requests.iter().map(Vec::as_slice)),
        &pe_args.include_glob,
        &datas,
    )? {
        if lld && !object {
            late_includes.push(name);
        } else {
            optional_directives.push(DirectiveOption::Include.spell(&name));
        }
    }
    command_directives.extend(require_defined.iter().map(|name| DirectiveOption::Include.spell_str(name)));
    bald_pe_command_symbols::append_alias_directives(&mut command_directives, defsym_aliases, gnu);
    let source_input_count = paths.len();
    let has_directives = !command_directives.is_empty() || !optional_directives.is_empty() || !whole_roots.is_empty();
    if has_directives || !defsyms.is_empty() {
        let object_machine = pe_args.machine.or_else(|| {
            datas
                .iter()
                .filter(|data| coff::is_coff(data))
                .map(|data| {
                    let at = if coff_archive::is_bigobj(data) { 6 } else { 0 };
                    u16::from_le_bytes([data[at], data[at + 1]])
                })
                .find(|machine| *machine != IMAGE_FILE_MACHINE_UNKNOWN)
        });
        let machine = if let Some(machine) = object_machine {
            machine
        } else if let Some((data, path)) = datas.iter().zip(&paths).find(|(data, _)| bald_llvm_lto::is_bitcode(data)) {
            lto.parse(par, path.display().to_string(), data)?.header.machine
        } else {
            // A link of libraries alone takes the first library's machine,
            // as the output does below; x64 only when none names one.
            datas
                .iter()
                .filter(|data| coff_archive::is_archive(data))
                .find_map(|data| coff_data_machine(data))
                .or(machine)
                .unwrap_or(IMAGE_FILE_MACHINE_AMD64)
        };
        if has_directives {
            let data = directives::object_bytes(
                machine,
                command_directives[..optional_start]
                    .iter()
                    .map(String::as_bytes)
                    .chain(optional_directives.iter().map(Vec::as_slice))
                    .chain(command_directives[optional_start..].iter().map(String::as_bytes)),
            )?;
            paths.insert(0, bald_coff_types::SyntheticObject::CommandLine.name().into());
            datas.insert(0, input_context.storage().retain(data).as_slice());
            lazy.insert(0, false);
        }
        if !defsyms.is_empty() {
            let data = bald_pe_command_symbols::absolute_object(machine, defsyms)?;
            paths.insert(0, bald_coff_types::SyntheticObject::Defsym.name().into());
            datas.insert(0, input_context.storage().retain(data).as_slice());
            lazy.insert(0, false);
        }
        let prefix = paths.len() - source_input_count;
        if prefix != 0 && !scan_groups.is_empty() {
            scan_groups = scan_groups.into_iter().map(|(slot, group)| (slot + prefix, group)).collect();
        }
    }
    timer.phase("pe-load");
    let mut explicit_exports = pe_args
        .exports
        .iter()
        .map(|value| bald_pe_export_request::parse_export(value.as_bytes(), "command line"))
        .collect::<Result<Vec<_>>>()?;
    let command_export_count = explicit_exports.len();
    if let Some(definition) = &mut module_definition {
        explicit_exports.append(&mut definition.exports);
    }
    let mut gnu_export_slots = Vec::new();
    if !definition_ranges.is_empty() {
        gnu_export_slots.resize(explicit_exports.len(), 0);
        let inputs = paths.iter().enumerate().filter(|(_, path)| definition_inputs.contains(*path));
        let positions: rustc_hash::FxHashMap<_, _> = inputs.rev().map(|(i, path)| (path, i)).collect();
        for (path, range) in definition_ranges {
            let slot = *positions.get(&path).context("DEF input event disappeared")?;
            gnu_export_slots[command_export_count + range.start..command_export_count + range.end].fill(slot);
        }
    }
    if !whole_imports.is_empty() {
        let inputs = paths.iter().enumerate().rev().map(|(i, path)| (bald_input_file_name::of_path(path), i));
        let positions: rustc_hash::FxHashMap<_, _> = inputs.collect();
        for import in &mut whole_imports {
            let position = positions.get(import.library.as_str());
            import.member.0 = *position.context("whole import archive disappeared from inputs")?;
        }
    }
    let mut extraction_cache = ExtractionCache::default();
    extraction_cache.types_ahead = types_ahead;
    extraction_cache.scan_groups = scan_groups;
    extraction_cache.gnu_export_slots = gnu_export_slots;
    extraction_cache.archive_origins = archive_origins;
    extraction_cache.same_bytes = same_bytes.clone();
    extraction_cache.rewrite_member = rewrite_member;
    extraction_cache.arm64ec = pe_args.machine == Some(bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC);
    extraction_cache.eager_imports = whole_imports.clone();
    extraction_cache.optional_gc_roots.extend(ltcg.optional.iter().cloned().chain(whole_roots));
    late_includes.extend(ltcg.optional);
    extraction_cache.optional_roots = late_includes;
    extraction_cache.script_defined = request.script_definitions(&implicit_assignments, gnu);
    extraction_cache.replay = bald_pe_selection_facts::replay::recorded(input_context, request);
    let mut generated_slots: Vec<usize> = Vec::new();
    let mut native_before_lto: Option<rustc_hash::FxHashSet<usize>> = None;
    let mut auto_imports = bald_pe_auto_import_aliases::Aliases::default();
    let mut stdcall_fixups =
        stdcall::Fixups { dll_cdecl, x64: !i386, undecorated_only: lld, ..stdcall::Fixups::default() };
    let mut import_wrap = bald_pe_driver_extract::import_wrap::Roots::default();
    let mut eager_entry_definitions = None;
    let mut fallbacks = Fallbacks { force_multiple: pe_args.force_multiple, ..Default::default() };
    let mut includes = inputs::DefaultIncludes::new(&pe_args.include_optional, &pe_args.include_glob);
    let read_library = |path: &std::path::Path| {
        let data = mmap_input(par, input_context, path)?;
        bald_pe_thin_inputs::detect_thin(input_context, request, implicit_ltcg || ltcg.direct, path, data)?;
        Ok(bald_pe_driver_paths::binary::library(pe_args.machine, data, input_context))
    };
    if pe_args.lld_link && !pe_args.lld_mingw {
        bald_pe_driver_extract::add_eager_default_libraries(
            par,
            (&entry, &lazy),
            &mut extraction_cache,
            &mut lto,
            &mut |name| timer.phase(name),
            &mut default_libraries,
            (lib_dirs, pe_args.no_default_libraries, true),
            input_context.cache_recorder(),
            (&mut paths, &mut datas, &mut fallbacks),
            read_library,
        )?;
    }
    let (mut objects, imports) = loop {
        includes.extend(par, &datas, &fallbacks.requesters, &mut extraction_cache.optional_roots)?;
        lto.add_whole_bitcode(&mut default_libraries.whole_bitcode);
        let (mut objects, mut imports) = extract_coff_inputs(
            par,
            &paths,
            &datas,
            &entry,
            ExportRoots {
                requests: &explicit_exports,
                i386: prefix,
                msvc: pe_args.lld_link,
                gnu,
                auto_import: pe_args.auto_import.unwrap_or(true),
                mingw: pe_args.lld_mingw,
                fixup: pe_args.stdcall.fixup,
            },
            (&lazy, &mut fallbacks),
            &mut extraction_cache,
            &mut lto,
            &mut |name| timer.phase(name),
        )?;
        if let Some(object) = bald_pe_driver_lto::first_gcc_lto_slim(par, &objects) {
            bail!(
                "{}: GCC LTO (-flto) input, but no linker plugin is available for PE: \
                 recompile without -flto or with -ffat-lto-objects",
                object.name
            );
        }
        settings = if lld {
            directives::image_settings(par, &objects)?
        } else if !request.ld_lld {
            directives::gnu_image_settings(objects.iter().map(|object| &**object))
        } else {
            directives::ImageSettings::default()
        };
        if !pe_args.entry.omitted()
            && (defaulted_entry || directive_entries.contains(&requested_entry))
            && let Some(name) = settings.entry.clone()
            && directive_entries.insert(name.clone())
        {
            entry = if i386 { I386Entry::Explicit(&name).decorate(driver) } else { name.clone() };
            requested_entry = name;
            defaulted_entry = false;
            continue;
        }
        let subsystem = settings.subsystem(pe_args.subsystem);
        let lld_link_inference = msvc_entries && subsystem.is_none();
        if !i386 && objects.iter().any(|object| object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386) {
            i386 = true;
            prefix = true;
            if !pe_args.entry.omitted() {
                entry = decorate(&entry, defaulted_entry);
                continue;
            }
        }
        if !dll && defaulted_entry && !wdm {
            // Infer the CRT startup from application definitions, including lazy archive symbols.
            // Do this before discovering more CRT libraries: pulling mainCRTStartup for a wmain
            // application otherwise creates an unresolved reference to main.
            let mains = main_definitions(par, &mut eager_entry_definitions, &mut extraction_cache, prefix);
            let startup = crt_startup(mains, subsystem.filter(|_| gnu), subsystem, (msvc_entries, lld_link_inference));
            let startup = if prefix { format!("_{startup}") } else { startup.to_owned() };
            let startup = if pe_args.lld_link {
                mangled_entry(par, &startup, i386, &extraction_cache).unwrap_or(startup)
            } else {
                startup
            };
            if entry != startup {
                entry = startup;
                continue;
            }
        }
        if !add_next_pe_default_libraries(
            par,
            &objects,
            &mut default_libraries,
            (lib_dirs, pe_args.no_default_libraries, lld),
            input_context.cache_recorder(),
            (&mut paths, &mut datas, &mut extraction_cache.archive_origins, &mut fallbacks.requesters),
            read_library,
        )? {
            // lld-link looks for an undefined entry's mangled spelling once every requested library is read.
            if lld
                && !pe_args.entry.omitted()
                && (!defaulted_entry || dll)
                && let Some(mangled) = mangled_entry(par, &entry, i386, &extraction_cache)
            {
                entry = mangled;
                continue;
            }
            if late_wrapping.as_mut().is_some_and(|stage| stage.activate(&objects, &mut extraction_cache)) {
                continue;
            }
            let original_objects = if let Some(stage) = &mut late_wrapping {
                Some(stage.rewrite(&mut objects, |data| lto.is_generated(data), |data| lto.wrapped_summary(data))?)
            } else {
                None
            };
            if lld
                && import_wrap.apply(
                    input_context,
                    (&mut objects, &mut imports),
                    (&mut paths, &mut datas),
                    &extraction_cache,
                    (wrap, i386, !lto.has_ir()),
                )?
            {
                extraction_cache.reset();
                eager_entry_definitions = None;
                continue;
            }
            if (i386
                || !pe_args.lld_link
                    && !request.ld_lld
                    && objects.first().is_some_and(|object| object.header.machine == IMAGE_FILE_MACHINE_AMD64))
                && (!pe_args.lld_link || pe_args.lld_mingw || !pe_args.stdcall.fixup_warnings)
                && pe_args.stdcall.fixup
                && let Some(directives) = stdcall_fixups.discover(
                    par,
                    &objects,
                    &imports,
                    if gnu && dll && defaulted_entry { "" } else { &entry },
                    explicit_exports.iter().filter_map(bald_pe_extract_types::explicit_local_export_target),
                    &extraction_cache,
                )?
            {
                let bytes = directives::object(objects[0].header.machine, &directives)?;
                paths.push(bald_coff_types::SyntheticObject::StdcallFixup.name().into());
                datas.push(input_context.storage().retain(bytes).as_slice());
                // Appended like a default library: indexes stay, traversal restarts.
                extraction_cache.completed = None;
                eager_entry_definitions = None;
                continue;
            }
            if pe_args.auto_import.unwrap_or(!pe_args.lld_link)
                && let Some(aliases) = auto_imports.discover(par, &objects, &imports, &extraction_cache, gnu)?
            {
                let bytes = auto_imports.object((&objects, pe_args.machine), &aliases, &extraction_cache, i386)?;
                paths.push(bald_coff_types::SyntheticObject::AutoImport.name().into());
                datas.push(input_context.storage().retain(bytes).as_slice());
                fallbacks.hand_back(objects, imports);
                extraction_cache.completed = None;
                eager_entry_definitions = None;
                continue;
            }
            if let Some(generated) = lto.compile(
                par,
                &objects,
                bald_pe_driver_lto_roots::Roots {
                    entry: &entry,
                    optional: &extraction_cache.optional_roots,
                    exports: &explicit_exports,
                    export_all: pe_args.export_all_symbols,
                    auto_export: dll
                        && (!pe_args.lld_link || pe_args.lld_mingw)
                        && !(pe_args.exclude_all_symbols || pe_args.gnu_dll_only),
                    i386,
                    stdcall: bald_pe_write_types::StdcallExports {
                        msvc: lld,
                        mingw: pe_args.stdcall.mingw || request.ld_lld,
                        ..pe_args.stdcall
                    },
                    filter: bald_pe_auto_export::filter::AutoExportFilter {
                        raw_symbols: None,
                        lld,
                        eager_members: Some(&eager_exports),
                        symbols: &pe_args.excluded_symbols,
                        symbol_set: None,
                        excluded_bytes: module_definition.as_ref().map_or(&[], |def| &def.excluded_symbols),
                        libraries: &pe_args.excluded_libraries,
                        modules: &pe_args.excluded_modules,
                        version_script: request.version_script,
                        i386,
                        no_default_excludes: pe_args.no_default_excludes,
                    },
                },
                bald_pe_lto_policy::Unresolved {
                    imports: &imports,
                    allowed: pe_args.force_unresolved || request.noinhibit_exec || request.ignore_ir_undefined,
                    demangle: !pe_args.no_demangle && request.diagnostics.demangles(),
                    error_limit,
                },
            )? {
                if !lto.gnu_ld() && native_before_lto.is_none() {
                    native_before_lto = Some(
                        objects.iter().filter(|o| !lto.is_summary(o.data)).map(|o| o.data.as_ptr() as usize).collect(),
                    );
                }
                let empty = directives::object(objects[0].header.machine, &[])?;
                let empty = input_context.storage().retain(empty).as_slice();
                for &slot in &generated_slots {
                    datas[slot] = empty;
                }
                for (i, object) in generated.into_iter().enumerate() {
                    if let Some(&slot) = generated_slots.get(i) {
                        datas[slot] = object;
                    } else {
                        generated_slots.push(datas.len());
                        let name = if i == 0 {
                            format!("{}.lto.obj", request.output().display())
                        } else {
                            format!("{}.lto.{i}.obj", request.output().display())
                        };
                        paths.push(if lld { name } else { format!("<{name}>") }.into());
                        datas.push(object);
                    }
                }
                extraction_cache.reset_after_lto(original_objects.as_deref().unwrap_or(&objects), &imports, |data| {
                    !lto.is_summary(data)
                });
                eager_entry_definitions = None;
                timer.phase("pe-lto");
                continue;
            }
            break (objects, imports);
        };
        extraction_cache.completed = Some(CompletedExtraction {
            entry: entry.clone(),
            eager_count: extraction_cache.object_slots.len(),
            objects,
            imports,
        });
    };
    drop(late_wrapping);
    warnings.extend(lto.take_warnings().into_iter().map(Into::into));
    let mut imports = imports;
    if !direct_dll_paths.is_empty() {
        for import in &mut imports {
            import.direct_dll = direct_dll_paths.contains(&import.library);
        }
    }
    let target = pe_args.machine.or(objects.first().map(|object| object.header.machine)).filter(|_| pe_args.lld_link);
    warnings.extend(bald_pe_driver_entry::machine_conflicts(target, &paths, &datas));
    let warn = !gnu && !pe_args.ignore_imported_dll_main();
    warnings.extend(bald_pe_driver_extract::imported_dll_main_warnings(par, &extraction_cache, &paths, i386, warn));
    if msvc_entries && !dll && !wdm {
        let mains = main_definitions(par, &mut eager_entry_definitions, &mut extraction_cache, prefix);
        warnings.extend(bald_pe_driver_entry::inference_warnings(
            mains,
            settings.subsystem(pe_args.subsystem).map(|subsystem| subsystem.0),
            defaulted_entry,
        ));
    }
    let subsystem = if pe_args.lld_mingw && settings.subsystem(pe_args.subsystem).is_none() {
        Some(if dll { SUBSYSTEM_GUI } else { SUBSYSTEM_CONSOLE })
    } else if pe_args.lld_link && settings.subsystem(pe_args.subsystem).is_none() {
        if dll {
            Some(SUBSYSTEM_GUI)
        } else {
            let mains = main_definitions(par, &mut eager_entry_definitions, &mut extraction_cache, prefix);
            infer_subsystem(mains)
        }
    } else {
        None
    };
    let auto_export_exclusions = if (dll || pe_args.export_all_symbols) && lld {
        // The interner lists its `__imp_` spellings: walking every name for them took 33 ms of Chromium's link.
        (extraction_cache.names.import_names())
            .filter_map(|(_, name)| name.strip_prefix(b"__imp_").map(<[u8]>::to_vec))
            .chain(lto.locally_imported_definitions().map(<[u8]>::to_vec))
            .collect()
    } else {
        Default::default()
    };
    let relocator: &[u8] = if i386 { b"__pei386_runtime_relocator" } else { b"_pei386_runtime_relocator" };
    let runtime_relocator_known = lld && extraction_cache.names.lookup(relocator).is_some();
    let roots = std::mem::take(&mut extraction_cache.optional_gc_roots);
    let auto_import_linear = extraction_cache.scan_groups.is_empty();
    let selection_facts =
        bald_pe_selection_facts::take(input_context, (&mut extraction_cache, &paths), pe_args.lld_link).map(
            |pending| {
                Box::new(move |par: &bald_par::Par, objects: &[coff::CoffObject<'link>]| pending.record(par, objects))
                    as _
            },
        );
    let response_paths = response_paths.map(|mut response| {
        response.extend(fallbacks.requesters.iter().map(|(slot, _)| ("/defaultlib:", paths[*slot].clone())));
        response
    });
    if let Some(before) = native_before_lto.filter(|_| !lto.gnu_ld()) {
        inputs::order_lto_objects(&mut objects, |o| {
            if lto.is_generated(o.data) {
                1
            } else if lto.is_summary(o.data) || before.contains(&(o.data.as_ptr() as usize)) {
                0
            } else {
                2
            }
        });
    }
    let (symbol_names, mut selected_objects) = bald_pe_driver_extract::finish(extraction_cache, fallbacks, objects);
    let retained_imports = if !request.gc_sections && lto.has_ir() && !imports.is_empty() {
        let selected: rustc_hash::FxHashSet<_> = imports.iter().map(|i| i.name.as_slice()).collect();
        let aliases = coff::alternate_names(selected_objects.objects())?
            .into_iter()
            .map(|(from, to)| (from.to_vec(), to.to_vec()))
            .collect();
        Some((selected, aliases))
    } else {
        None
    };
    selected_objects.replace_summaries(&lto, retained_imports.as_ref())?;
    drop(retained_imports);
    let lto_emitted = lto.take_emitted();
    let mut comdats = lto.take_comdats();
    // `--allow-multiple-definition` alone is silent, as in GNU ld.
    if pe_args.force_multiple || request.noinhibit_exec {
        warnings.append(&mut comdats.duplicates);
        warnings.append(&mut comdats.strong.warnings);
    }
    let thin_paths = lto.into_thin_paths();
    let mut objects = selected_objects.into_owned(par)?;
    for object in &mut objects {
        if let Some(selected) =
            comdats.native.get_mut(&(object.data.as_ptr() as usize)).and_then(|rows| rows.pop_front())
        {
            object.selected_comdats = selected;
        }
        comdats.strong.apply(object)?;
        comdats.weak.apply(object);
    }
    inputs::retain_optional_definitions(input_context, &mut objects, &imports, &roots)?;
    if !ltcg.required.is_empty() && !pe_args.force_unresolved && !request.noinhibit_exec {
        bald_pe_msvc_inputs::check_required(&ltcg.required, &objects, &imports)?;
    }
    // pep.em fixes up silently; only i386 warns.
    stdcall_fixups.append_warnings(pe_args.stdcall.fixup_warnings && i386, pe_args.lld_link, &mut warnings);
    bald_pe_input_policy::script(&request.script_machines, request.script_sections, &objects)?;
    timer.phase("pe-parse");
    Ok((
        LoadedInputs {
            msvc_ltcg: bald_pe_msvc_inputs::generated_index(ltcg.generated, &objects),
            msvc_weak,
            symbol_names,
            implicit_assignments,
            objects,
            imports,
            entry,
            paths,
            response_paths,
            datas,
            whole_archives: std::mem::take(&mut default_libraries.whole),
            thin_paths,
            resource_paths,
            type_server_inputs,
            type_facts: Default::default(),
            module_definition,
            explicit_exports,
            auto_import_names: auto_imports.names,
            auto_import_linear,
            runtime_relocator_known,
            auto_export_exclusions,
            subsystem,
            settings,
            warnings,
            lto_emitted,
            selection_facts,
        },
        compact_arena,
    ))
}

#[inline(always)]
fn merge_definition(
    current: &mut Option<ModuleDefinition>,
    mut next: ModuleDefinition,
    origin: DefinitionOrigin,
    gnu: bool,
) {
    // GNU ld ignores positional SECTIONS. Select before merging with /DEF:.
    if gnu && origin == DefinitionOrigin::Positional {
        next.directives.clear();
    }
    if gnu && let Some(old) = current.as_mut() {
        old.merge(next);
    } else {
        *current = Some(next);
    }
}

#[inline(always)]
fn append_definition_directives(command: &mut Vec<String>, definition: Option<&ModuleDefinition>) {
    if let Some(definition) = definition {
        command.extend_from_slice(&definition.directives);
    }
}
