use anyhow::{Context, Result, bail, ensure};
use bald_coff as coff;
use bald_input_file_name::of_path as native_name;
use bald_input_load::{InputContext, mmap_input};
use bald_pe_definition_types::override_sizes;
use bald_pe_driver_directives as directives;
use bald_pe_driver_lld_options as lld_options;
use bald_pe_driver_types::{LinkRequest, LoadedInputs};
use bald_pe_implib::{driver_definition_file, lld_link_import_library};
use bald_pe_incr_files as relink_files;
use bald_pe_resources::resources;
use bald_pe_write_link::{ImageDestination, link_timed};
use bald_pe_write_plan::{ImagePart, PeOptions, SUBSYSTEM_CONSOLE};
use bstr::BString;
use rayon::iter::ParallelIterator as _;
use std::io::Write as _;
const MAX_DETAILED_LOOSE_OBJECTS: usize = 4096;
pub fn finish<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    request: &LinkRequest<'_, '_>,
    loaded: LoadedInputs<'link>,
    timer: &mut bald_timing::Timer,
    implicit_ltcg: bool,
) -> Result<()> {
    let lld = request.lld();
    let (msvc_map_files, lld_map_files): (Vec<_>, Vec<_>) =
        request.map_files().partition(|&path| Some(path) == request.options.map.as_deref());
    let LinkRequest {
        common,
        output_transaction,
        noinhibit_exec,
        gc_sections,
        icf,
        incremental,
        incremental_requested,
        options: pe_args,
        diagnostics,
        gnu_build_id,
        retain_symbols,
        omagic,
        ld_lld,
        ..
    } = *request;
    // An ARM64EC image's code map follows every layout change: no patches yet.
    let incremental = incremental && !pe_args.machine.is_some_and(bald_coff_types::is_arm64ec);
    let output = request.output();
    let name = common.output_name.as_path();
    let mut image_base = common.image_base;
    // Refuse a report that would replace an input before the image is
    // written: reusing the previous output's file consumes it.
    for report in request.map_files().chain(pe_args.pdb.as_deref()) {
        output_transaction.check_artifact(par, report)?;
    }
    let command_dll = common.shared;
    let dll = command_dll || !lld && loaded.module_definition.as_ref().is_some_and(|definition| definition.library);
    let default_implib = request.default_implib();
    let out_implib = pe_args.out_implib.as_ref().or(default_implib.as_ref());
    let LoadedInputs {
        symbol_names,
        mut objects,
        imports,
        entry,
        paths,
        whole_archives,
        response_paths,
        datas,
        option_files,
        resource_paths,
        type_server_inputs,
        type_facts,
        module_definition,
        explicit_exports,
        auto_import_names,
        auto_import_linear,
        runtime_relocator_known,
        auto_export_exclusions,
        subsystem: inferred_subsystem,
        settings,
        warnings: load_warnings,
        implicit_assignments,
        selection_facts,
        ..
    } = loaded;
    ensure!(
        !ld_lld || module_definition.as_ref().is_none_or(|definition| definition.excluded_symbols.is_empty()),
        "unknown module-definition directive EXCLUDE_SYMBOLS"
    );
    let directive_warnings = directives::validate(par, &objects, !lld, pe_args.native_msvc, diagnostics)?;
    if lld && input_context.verbose() {
        bald_pe_verbose::directives(&objects);
        // An executable's entry that neither the command line nor a directive named.
        let inferred = !dll && !pe_args.entry.omitted() && !common.entry.requested() && settings.entry.is_none();
        bald_pe_verbose::entry(&entry, inferred && pe_args.lld_link);
        bald_pe_verbose::auto_imports(&auto_import_names, &imports);
    }
    let mut excluded_symbols = pe_args.excluded_symbols.clone();
    // Read only by the automatic exports of a DLL or --export-all-symbols: rustc's objects list thousands each.
    if dll || pe_args.export_all_symbols {
        directives::excluded_symbols(par, &objects, &mut excluded_symbols);
    }
    if !pe_args.lld_link
        && !ld_lld
        && let Some(definition) = &module_definition
    {
        excluded_symbols
            .extend(definition.excluded_symbols.iter().map(|name| bald_input_file_name::encode(name).into_owned()));
    }
    if lld {
        par.iter_mut(&mut objects).for_each(coff::CoffObject::discard_info_sections);
    }
    let output_name =
        name.file_name().map_or_else(|| BString::from("a.dll"), |name| BString::from(name.as_encoded_bytes()));
    let definition_name = module_definition.as_ref().and_then(|definition| definition.image_name(!lld, dll));
    let import_name = definition_name.clone().unwrap_or_else(|| output_name.clone());
    let dll_name = if lld { output_name } else { import_name.clone() };
    let subsystem = match settings.subsystem(pe_args.subsystem) {
        Some(subsystem) => subsystem.0,
        // lld-link infers it from main, wmain, WinMain or wWinMain.
        None if pe_args.lld_link => inferred_subsystem.context("subsystem must be defined")?,
        None if ld_lld && dll => bald_pe_write_plan::SUBSYSTEM_GUI,
        None => SUBSYSTEM_CONSOLE,
    };
    if !lld {
        bald_pe_gnu_defaults::expand_dwarf(&mut objects, input_context.storage())?;
    }
    // GNU ld keeps DWARF unless stripping; lld-link with /DEBUG.
    let keep_dwarf = if pe_args.lld_link { pe_args.debug_dwarf } else { !common.strip_debug && !common.strip_all };
    if keep_dwarf {
        for object in &mut objects {
            object.keep_dwarf();
        }
    }
    if !lld {
        for object in &mut objects {
            let machine = object.header.machine;
            for section in &mut object.sections {
                let ch = section.characteristics;
                section.characteristics = bald_coff_types::gnu_default_alignment(ch, machine).unwrap_or(ch);
            }
        }
    }
    // /MACHINE names the image's machine when the first object's is one its
    // links take: an ARM64EC link's objects are x64 and ARM64 ones too.
    let machine = match (pe_args.machine, objects.iter().map(|o| o.header.machine).find(|&machine| machine != 0)) {
        (Some(expected), Some(found)) if bald_coff_types::compatible_machine(expected, found) => expected,
        (expected, found) => found.or(expected).unwrap_or(bald_coff_types::IMAGE_FILE_MACHINE_AMD64),
    };
    if pe_args.machine.is_none()
        && let Some(object) = objects.iter().find(|o| o.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC)
        && matches!(
            machine,
            bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC
                | bald_coff_types::IMAGE_FILE_MACHINE_ARM64
                | bald_coff_types::IMAGE_FILE_MACHINE_AMD64
        )
    {
        return Err(bald_error::invalid_invocation(format!(
            "{}: an ARM64EC object does not choose the image's machine: link with /MACHINE:ARM64EC",
            object.name
        )));
    }
    let i386 = machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    if !pe_args.lld_link
        && !ld_lld
        && let Some(option) = pe_args.gnu_emulation_options.invalid_for(i386)
    {
        anyhow::bail!("unrecognized option: {option}");
    }

    if lld && !request.wrap.is_empty() {
        for bytes in bald_pe_command_symbols::import_wrap::objects(
            &objects,
            imports.iter().map(|import| import.name.as_slice()),
            request.wrap,
            machine,
        )? {
            let bytes = input_context.storage().retain(bytes);
            objects.push(coff::CoffObject::parse("<wrap import>", bytes)?);
        }
    }
    if lld && !auto_import_names.is_empty() {
        let aliases = bald_pe_auto_import_aliases::refptr_aliases(par, &mut objects, &auto_import_names);
        if !aliases.is_empty() {
            let bytes = bald_pe_auto_import_aliases::object(machine, &aliases)?;
            let bytes = input_context.storage().retain(bytes);
            objects.push(coff::CoffObject::parse("<auto-import refptr>", bytes)?);
        }
    }
    if pe_args.support_old_code
        && !matches!(
            machine,
            bald_coff_types::IMAGE_FILE_MACHINE_AMD64
                | bald_coff_types::IMAGE_FILE_MACHINE_I386
                | bald_coff_types::IMAGE_FILE_MACHINE_ARM64
        )
    {
        return Err(bald_error::unsupported(
            "--support-old-code requires ARM/Thumb interworking support for this target",
        ));
    }
    // GNU ld's own naming, where these change nothing, is all Bald has:
    // i386 C names with a leading underscore, other machines' without.
    if let Some(underscore) = pe_args.leading_underscore
        && underscore != i386
        && machine != bald_coff_types::IMAGE_FILE_MACHINE_AMD64
    {
        return Err(bald_error::unsupported(format!(
            "--{}leading-underscore is not supported: Bald names {} C symbols {} a leading underscore",
            if underscore { "" } else { "no-" },
            if i386 { "i386" } else { "this machine's" },
            if i386 { "with" } else { "without" },
        )));
    }
    if let Some(expected) = pe_args.machine
        && machine != expected
    {
        let first = objects.iter().find(|object| object.header.machine == machine);
        let name = first.map_or(String::new(), |object| format!("{}: ", object.name));
        bail!("{name}input machine {machine:#x} does not match /MACHINE {expected:#x}");
    }
    let mut warnings = load_warnings;
    bald_pe_option_warnings::collect(&objects, pe_args, ld_lld, &mut warnings);
    if bald_pe_option_warnings::no_machine(&objects, !imports.is_empty(), pe_args) {
        warnings.push(bald_pe_option_warnings::NO_MACHINE.into());
    }
    // A patch builds the resources again from the `.res` files alone.
    if incremental && input_context.cache_read().is_enabled() && pe_args.pdb_stripped.is_none() {
        let merged = pe_args.manifest_embed || objects.iter().any(bald_pe_resources_read::has_resources);
        relink_files::note_resources(input_context.cache_read(), &resource_paths, merged, (machine, dll, ld_lld));
    }
    let read_option_file = |path: &std::path::Path| match option_files.get(path) {
        Some(bytes) => Ok(bytes.to_vec()),
        None => std::fs::read(path),
    };
    let resource_data = resources::build_inputs(
        par,
        &resource_paths,
        &read_option_file,
        &mut objects,
        pe_args,
        machine,
        (dll, ld_lld),
        input_context.cache_recorder(),
        &mut warnings,
    )?;
    let function_pad_min = lld_options::function_padding(&mut objects, pe_args, machine)?;
    timer.phase("pe-resources");
    // The objects outlive this function (see `defer_incremental_record`), and so do their bytes.
    let resource_data = resource_data.map(|data| input_context.storage().retain(data));
    if let Some(data) = resource_data {
        objects.push(coff::CoffObject::parse(bald_coff_types::SyntheticObject::Resources.name(), data)?);
    }
    // Spare initializer-table entries a patch may give a new static
    // initializer: null entries, which the CRT's table walk skips.
    let spare_data = (incremental
        && objects
            .iter()
            .any(|object| (0..object.sections.len()).any(|si| object.section_name_at(si).starts_with(b".CRT$XC"))))
    .then(|| input_context.storage().retain(spare_initializers(machine)));
    if let Some(data) = spare_data {
        objects.push(coff::CoffObject::parse(bald_coff_types::SyntheticObject::Incremental.name(), data)?);
    }
    // lld-link parses ordinary PE header options before `/DEF`, then applies each nonzero definition-file field
    // independently. Thus a definition reserve can replace `--stack` while an omitted commit keeps the command
    // line's commit, and VERSION 0.5 changes only the minor component.
    let mut header = bald_pe_gnu_defaults::header(pe_args, machine, &objects, common.strip_all, ld_lld);
    // `.drectve` /SUBSYSTEM and /STACK replace the command line's; a subsystem version sets the OS version too.
    if let Some(version) = settings.subsystem_version {
        header.subsystem_version = version;
        header.os_version = version;
    }
    let mut stack_reserve = settings.stack_reserve.unwrap_or(header.stack_reserve);
    let mut stack_commit = settings.stack_commit.unwrap_or(pe_args.header.stack_commit);
    // BFD writes a checksum for every GNU-personality image.
    let release = pe_args.release || settings.release || !lld;
    let mut heap_reserve = pe_args.header.heap_reserve;
    let mut heap_commit = pe_args.header.heap_commit;
    let mut image_version = header.image_version;
    if let Some(definition) = &module_definition {
        if let Some(value) = definition.image_base.filter(|&value| value != 0) {
            image_base = Some(value);
        }
        // GNU ld: the command line's sizes win, and VERSION sets nothing.
        // A `/DEF:` file keeps lld-link's precedence.
        let gnu = !lld && pe_args.definitions.is_empty();
        let unset = |bit: u8| !gnu || pe_args.header.gnu_explicit & bit == 0;
        if unset(bald_args_pe::explicit::STACK_RESERVE) {
            override_sizes(definition.stack.image(), &mut stack_reserve, &mut stack_commit, gnu);
        }
        if unset(bald_args_pe::explicit::HEAP_RESERVE) {
            override_sizes(definition.heap.image(), &mut heap_reserve, &mut heap_commit, gnu);
        }
        if let Some((major, minor)) = definition.image_version.filter(|_| !gnu) {
            if major != 0 {
                image_version.0 = major;
            }
            if minor != 0 {
                image_version.1 = minor;
            }
        }
    }
    if !lld {
        directives::override_gnu_sizes(
            &settings,
            i386,
            (&mut stack_reserve, &mut stack_commit),
            (&mut heap_reserve, &mut heap_commit),
        );
    }
    if i386 {
        // Flags shared with an x64 link, such as `--image-base=0x140000000`.
        for (name, value) in [
            ("image base", image_base.as_mut()),
            ("stack reserve", Some(&mut stack_reserve)),
            ("stack commit", Some(&mut stack_commit)),
            ("heap reserve", Some(&mut heap_reserve)),
            ("heap commit", Some(&mut heap_commit)),
        ] {
            if let Some(value) = value.filter(|value| **value > u64::from(u32::MAX)) {
                let kept = *value & u64::from(u32::MAX);
                warnings.push(format!("{name} {value:#x} does not fit a 32-bit image: using {kept:#x}").into());
                *value = kept;
            }
        }
    }
    // What patches record of the archives is worked out alongside the link,
    // which receives it when it records its state.
    // The stripped companion is regenerated on a changed link. Exact null
    // links use the separate output proof and need no patch records.
    // A /GL retry discovered after cache setup must also skip recording
    // patch data for C2's temporary objects.
    let record_patches = !implicit_ltcg && input_context.cache_read().is_enabled() && pe_args.pdb_stripped.is_none();
    let (archive_sender, archive_receiver) = (incremental && record_patches).then(std::sync::mpsc::channel).unzip();
    // A patch would leave the checksum, hashed timestamp, function order and
    // hot-patch padding stale: these links are always full.
    let incremental = incremental
        && !(pe_args.release || settings.release)
        && !pe_args.repro
        && pe_args.order.is_empty()
        && function_pad_min == 0;
    // Loose objects, and the archive members recent patches found
    // changed, get growth slots and patch records.
    let incremental_inputs = (incremental.then(|| -> rustc_hash::FxHashSet<String> {
        let loose: rustc_hash::FxHashSet<_> =
            paths.iter().map(|path| bald_input_name::stable_input_name(&native_name(path)).into_owned()).collect();
        let sizes: rustc_hash::FxHashMap<&str, u64> =
            objects.iter().map(|object| (object.name.as_str(), object.data.len() as u64)).collect();
        let hot = relink_files::hot_objects(input_context, &sizes);
        // Every loose object recorded in detail costs tens of KiB of state and
        // image; past a few thousand only those recent patches changed are, and
        // the rest are recorded where they lie, which a first edit rebuilds from.
        let loose_hot = loose.len() <= MAX_DETAILED_LOOSE_OBJECTS;
        objects
            .iter()
            .filter(|object| (loose_hot && loose.contains(&object.name)) || hot.contains(&object.name))
            .map(|object| object.name.clone())
            .collect()
    }))
    .filter(|slotted| !bald_pe_incr_reserve::reach::short(par, &objects, slotted));
    let incremental = incremental_inputs.is_some();
    // A MinGW link auto-imports where a reference needed it.
    let auto_import = pe_args.eager_auto_import() || !auto_import_names.is_empty();
    // As in lld-link, skip unreadable PDB inputs with a warning.
    let mut read_pdb_input = |path: &std::path::Path| {
        read_option_file(path)
            .inspect_err(|_| warnings.push(format!("Cannot open input file: {}", path.display()).into()))
            .ok()
    };
    let generation = input_context.cache_recorder().next_generation();
    let mut opts = PeOptions {
        image: bald_pe_write_plan::ImageOptions {
            base: bald_pe_write_plan::DEFAULT_EXE_BASE,
            entry,
            dll,
            dll_name,
            subsystem,
            machine,
            file_alignment: pe_args.header.file_alignment,
            section_alignment: pe_args.header.section_alignment,
            stack_reserve,
            stack_commit,
            heap_reserve,
            heap_commit,
            os_version: header.os_version,
            version: image_version,
            subsystem_version: header.subsystem_version,
            // GNU ld's --disable-reloc-section leaves the relocations of a
            // DLL, or of an executable that exports anything.
            fixed: pe_args.fixed
                && (lld
                    || !(dll
                        || !explicit_exports.is_empty()
                        || pe_args.export_all_symbols && !pe_args.exclude_all_symbols
                        || directives::exports_any(&objects))),
            dynamic_base: if ld_lld && machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64 {
                true
            } else {
                pe_args.dynamic_base.unwrap_or(!pe_args.fixed)
            },
            nx_compat: pe_args.header.nx_compat,
            // A 32-bit image has no 64-bit address space to randomize in.
            high_entropy_va: pe_args.header.high_entropy_va && !i386,
            file_characteristics: lld_options::file_characteristics(pe_args) | header.characteristics,
            dll_characteristics: lld_options::dll_characteristics(pe_args, dll, ld_lld),
            large_address_aware: pe_args.large_address_aware.unwrap_or(!i386),
        },
        script_sections: bald_pe_driver_types::with_implicit_assignments(request.script_sections, implicit_assignments),
        section_starts: request.section_starts.to_vec(),
        command_absolute_values: bald_pe_command_symbols::absolute::wide_values(request.defsyms),
        replan: bald_relink_reuse::Session::open_derived(input_context.cache_read(), bald_relink_reuse::ReuseStore::Pe),
        auto_import,
        ignore_local_imports: pe_args.ignore_local_imports(),
        disable_runtime_pseudo_reloc: pe_args.disable_runtime_pseudo_reloc,
        runtime_relocator_known,
        auto_import_symbols: auto_import_names,
        incremental,
        incremental_record: record_patches,
        incremental_generation: generation,
        incremental_inputs,
        incremental_archives: archive_receiver.map(bald_par::Mutex::new),
        incremental_reserve_scales: if incremental { relink_files::reserve_scales(input_context) } else { Vec::new() },
        // `strip` cannot take the room out of a MinGW program, which did not ask for it.
        incremental_small_reserves: !incremental_requested && !pe_args.lld_link && keep_dwarf,
        gnu_dll_only: pe_args.gnu_dll_only,
        entry_fallback: (!lld).then_some(common.entry.requested() || common.entry.text() != "_start"),
        type_server_dir: output.parent().map(std::path::Path::to_path_buf),
        type_server_inputs,
        replaced_type_server: None,
        type_facts,
        ifcs: bald_pe_driver_types::ifc::load(par, input_context, pe_args, &objects)?,
        pdb_path: pe_args
            .pdb
            .as_ref()
            .map(|path| bald_pe_write_types::pdb::pdb_record_path(path, pe_args.pdb_alt_path.as_deref(), output, lld)),
        pdb_page_size: pe_args.pdb_page_size,
        pdb_environment: pe_args.pdb.as_ref().map(|pdb| {
            let driver = if pe_args.lld_link {
                bald_driver_options::Driver::Coff
            } else if ld_lld {
                bald_driver_options::Driver::Mingw
            } else {
                bald_driver_options::Driver::GnuPe
            };
            lld_options::pdb_environment(
                pdb,
                pe_args.pdb_source_path.as_deref(),
                &common.inputs,
                request.command_line,
                driver,
            )
        }),
        pdb_source_path: pe_args.pdb_source_path.as_ref().map(|path| native_name(path).into_owned()),
        natvis: pe_args
            .natvis
            .iter()
            .filter(|_| pe_args.pdb.is_some())
            .filter_map(|path| read_pdb_input(path).map(|bytes| (native_name(path).into_owned(), bytes)))
            .collect(),
        timestamp: pe_args.timestamp,
        cet_compat: pe_args.cet_compat,
        ex_dll_characteristics: pe_args.ex_dll_characteristics,
        checksum: release,
        repro: pe_args.repro,
        function_pad_min,
        dependent_load_flags: pe_args.dependent_load_flags,
        force_unresolved: pe_args.force_unresolved || noinhibit_exec,
        force_multiple: pe_args.force_multiple || noinhibit_exec,
        msvc_weak: loaded.msvc_weak,
        msvc_ltcg: loaded.msvc_ltcg,
        strict_absolutes: (pe_args.native_msvc || !lld) && !request.allow_multiple_definitions(),
        duplicate_weak: request.diagnose_duplicate_weak().then_some(pe_args.force_multiple),
        order: pe_args.order.clone(),
        separate_debug_directory: pe_args.no_dbg_dir_merge,
        build_id: request.build_id(),
        gnu_debug_directory: !pe_args.lld_link || pe_args.lld_mingw,
        debug_record: (ld_lld
            && (!common.strip_all && !common.strip_debug || pe_args.pdb.is_some() || gnu_build_id.is_some()))
            || (pe_args.lld_link && pe_args.debug_directory),
        require_entry: lld && !pe_args.entry.omitted(),
        no_call_graph_profile_sort: pe_args.no_call_graph_profile_sort,
        call_graph_order: pe_args.call_graph_order.clone(),
        call_graph_order_file: pe_args.call_graph_order_file,
        guard_cf: pe_args.guard_cf,
        // lld-link's: on for x86 unless MinGW (GNU ld writes no table).
        safe_seh: i386 && pe_args.lld_link && pe_args.safe_seh.unwrap_or(!pe_args.lld_mingw),
        gnu_symbols: !lld,
        gnu_dll: pe_args.gnu_dll,
        gnu_ld: !lld,
        leading_underscore: pe_args.leading_underscore,
        lld_link: pe_args.lld_link,
        // MinGW's PDB replaces the COFF symtab unless -S requests it too.
        // GNU ld's unless `-s`; lld-link's with /DEBUG:DWARF or SYMTAB.
        coff_symbols: if pe_args.lld_link {
            pe_args.debug_symtab
        } else if ld_lld {
            !common.strip_all && (pe_args.pdb.is_none() || common.strip_debug)
        } else {
            !common.strip_all
        },
        // lld-link's unless some /DEBUG value is DWARF.
        warn_long_section_names: pe_args.warn_long_sections(),
        mingw_section_names: ld_lld || pe_args.lld_mingw,
        short_section_names: pe_args.short_section_names,
        dos_stub: (pe_args.stub.as_deref())
            .map(|path| bald_pe_option_files::dos_stub(path, read_option_file(path)))
            .transpose()?,
        print_symbol_order: pe_args.print_symbol_order.clone(),
        error_limit: (diagnostics.error_limit(), !lld || ld_lld || pe_args.lld_mingw),
        pdb_streams: pe_args
            .pdb_streams
            .iter()
            .filter_map(|(name, path)| read_pdb_input(path).map(|bytes| (name.clone(), bytes)))
            .collect(),
        section_layout: match &pe_args.section_layout {
            Some(path) => bald_pe_option_files::section_layout(path, read_option_file(path), &mut warnings)?,
            None => Vec::new(),
        },
        keep_dwarf,
        discard_local_symbols: !pe_args.lld_link && common.discard_locals,
        retain_symbols: retain_symbols.filter(|_| !pe_args.lld_link).map(<[_]>::to_vec),
        writable_text: !pe_args.lld_link && omagic,
        no_seh: i386 && pe_args.no_seh,
        guard_longjmp: pe_args.guard_longjmp,
        guard_ehcont: pe_args.guard_ehcont,
        delay_load: pe_args.delay_load.clone(),
        delay_unload: pe_args.delay_unload,
        skip_export_metadata: out_implib.is_none() && pe_args.output_def.is_none(),
        base_file: pe_args.base_file.is_some(),
        // GNU ld's --exclude-all-symbols wins in either order; lld-link's does not.
        export_all_symbols: pe_args.export_all_symbols && (lld || !pe_args.exclude_all_symbols),
        auto_export_all: dll
            && (!pe_args.lld_link || pe_args.lld_mingw)
            && !(pe_args.exclude_all_symbols || pe_args.gnu_dll_only),
        auto_export_eager_members: bald_pe_auto_export::filter::eager_members(&paths, lld),
        stdcall: bald_pe_write_types::StdcallExports {
            msvc: lld,
            mingw: pe_args.stdcall.mingw || ld_lld,
            ..pe_args.stdcall
        },
        excluded_symbol_set: (excluded_symbols.len() > 32)
            .then(|| bald_pe_auto_export::filter::symbol_set(par, &excluded_symbols)),
        excluded_symbols,
        excluded_bytes: module_definition
            .as_ref()
            .map_or_else(Vec::new, |definition| definition.excluded_symbols.clone()),
        excluded_raw_symbols: auto_export_exclusions,
        excluded_libraries: pe_args.excluded_libraries.clone(),
        excluded_modules: pe_args.excluded_modules.clone(),
        version_script: request.version_script.cloned(),
        no_default_excludes: pe_args.no_default_excludes,
        exports: explicit_exports,
        allow_multiple_definition: common.allow_multiple_def,
        gc_sections,
        icf,
        verbose: lld && input_context.verbose(),
        map_names: (request.print_map || !lld_map_files.is_empty() || !msvc_map_files.is_empty())
            .then(|| bald_pe_map::display_names(&objects, &paths, &datas)),
        pdb_names: pe_args.pdb.is_some().then(|| {
            let base = pe_args.pdb_source_path.as_ref().map(|path| native_name(path));
            bald_pe_map::pdb_names(par, &objects, (&paths, &datas), base.as_deref())
        }),
        no_map_demangle: pe_args.no_demangle || !diagnostics.demangles(),
        lld_map: request.print_map || !lld_map_files.is_empty(),
        msvc_map: !msvc_map_files.is_empty(),
        map_exports: pe_args.map_exports,
        ..Default::default()
    };
    if let Some(image_base) = image_base {
        let first_section = image_base.checked_add(u64::from(pe_args.header.section_alignment));
        if first_section.is_none() && !pe_args.lld_link && !ld_lld {
            warnings.push("section below image base".into());
        }
        opts.image.base = image_base;
    } else if command_dll && pe_args.auto_image_base && !pe_args.lld_link {
        opts.image.base = bald_pe_write_plan::image_base::auto_image_base(
            &name.to_string_lossy(),
            i386,
            pe_args.auto_image_base_start,
        );
    } else if command_dll {
        // The DLL defaults of lld-link and GNU ld; EXEs keep 0x140000000,
        // or 0x400000 for i386.
        opts.image.base = if i386 { 0x1000_0000 } else { 0x1_8000_0000 };
    } else if i386 || machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64 && !opts.image.large_address_aware {
        // An x64 EXE restricted to the low 2 GiB needs a usable preferred
        // base even when /FIXED prevents the loader from rebasing it.
        opts.image.base = 0x40_0000;
    }
    for name in
        bald_pe_section_order::order_file::missing_order_symbols(&objects, &pe_args.order, i386, pe_args.lld_mingw)
            .into_iter()
            .filter(|_| !pe_args.ignore_missing_order())
    {
        warnings.push(format!("/order: missing symbol: {name} [LNK4037]").into());
    }
    // Any image is written beside the PDB (chrome.dll's 462 MB, written in pieces, then ends 5-45 ms after it, not
    // 120-160). Without a PDB, it is written while the next patch's state is recorded, unless a forked link records
    // it later: alone, the one writer took 59 ms of a MinGW image the late parallel write writes in 8.
    const MAX_PARALLEL_IMAGE_BYTES: usize = usize::MAX;
    let alongside = opts.incremental_record && !bald_input_cache_io::output_digest::forked();
    let overlap_image = request.can_overlap_output_writes(alongside, rayon::current_num_threads());
    // Part of such an output cannot be written again.
    let stream = bald_special_output::names_stdout(output) || bald_special_output::is_special(output);
    let overlap_image = overlap_image && !(stream && pe_args.pdb.is_some());
    let write_image = |par: &bald_par::Par, image: ImagePart<'_>| match image {
        ImagePart::Whole(image) => bald_output_io::write_fresh_file::<true>(par, output, image, output_transaction),
        ImagePart::At(at, bytes) => bald_pe_image_buf::write_at(&output_transaction.resolve(output), at, bytes)
            .with_context(|| format!("cannot write {}", output.display())),
    };
    // Keep the tracked file even if mapping succeeds. A linker script can discard
    // the mapped layout and produce the final image on the heap on its next pass.
    let mapped_output = bald_pe_image_buf::mapping_pays() && pe_args.pdb.is_none() && !stream;
    let image_file = bald_par::Mutex::new(None);
    let map_output = |par: &bald_par::Par, len: usize, room: usize| {
        let file = bald_output_io::create_artifact(par, output, output_transaction).ok()?;
        let image = file.try_clone().ok().and_then(|view| bald_pe_image_buf::ImageBuf::mapped(view, len, room));
        image_file.with(|image_file| *image_file = Some(file));
        image
    };
    // Compiler PDBs are read during PDB writing: record them for the cache
    // and for reports such as `/reproduce`, which must ship them too.
    if pe_args.pdb.is_some() && (input_context.cache_recorder().is_enabled() || input_context.record_dependencies) {
        // The objects of one project name one compiler PDB: probe each path
        // and map each file once, not once per object.
        let mut probed = rustc_hash::FxHashMap::default();
        let replaced = pe_args.pdb.as_deref().and_then(|pdb| bald_output_stage::followed_identity(pdb).ok());
        // Each object's candidates, found in parallel (serially, 0.12 s of
        // Chromium's 23,844 objects, none of which names a compiler PDB).
        let searches: Vec<Result<Vec<std::path::PathBuf>>> = {
            use rayon::prelude::*;
            par.iter(&objects)
                .map(|object| {
                    let types = object.codeview_types()?;
                    if types.is_empty() {
                        return Ok(Vec::new());
                    }
                    bald_pdb_type_server::type_server_search_paths(types, &object.name, opts.type_server_dir.as_deref())
                        .with_context(|| format!("{}: reading its .debug$T", object.name))
                })
                .collect()
        };
        for search in searches {
            for path in search? {
                if let Some(&found) = probed.get(&path) {
                    if found {
                        break;
                    }
                    continue;
                }
                let found = bald_input_probe::is_file(input_context.cache_recorder(), &path);
                // CMake's COMPILE_PDB_NAME can name the target's own PDB, whose
                // place the link's then takes. The next link reads that one,
                // so a patch has nothing to compare with.
                if found && replaced.is_some() && bald_output_stage::followed_identity(&path).ok() == replaced {
                    opts.replaced_type_server = Some(path.to_string_lossy().into_owned());
                    opts.incremental_record = false;
                    input_context.dependency_ledger().record(&path);
                    probed.insert(path, true);
                    break;
                }
                // The cache notes their content. Otherwise only the path is
                // needed: reading 1.8 GB of compiler PDBs here, serially, took
                // 0.27 s of O3DE's link before the type merge read them again.
                if found && input_context.cache_recorder().is_enabled() {
                    mmap_input(par, input_context, &path)?;
                } else if found {
                    // Reports read it from its path. Never the output, as for any input.
                    input_context.check_not_output(&path.to_string_lossy(), &path)?;
                    if input_context.record_dependencies {
                        input_context.dependency_ledger().record(&path);
                    }
                }
                probed.insert(path, found);
                if found {
                    break;
                }
            }
        }
    }
    relink_files::forget_state(input_context);
    // Released first, the build need not wait for the next patch's record: a job after the release makes it
    // (`LinkOutput::pending_record`), and it borrows the objects and options until then.
    opts.defer_incremental_record = opts.incremental_record && bald_input_cache_io::output_digest::forked();
    // SAFETY: none drops by reading what it borrows (nor the name table below);
    // the inputs outlive the link's storage, which holds them until the link ends.
    let (objects, opts): (&'link Vec<coff::CoffObject<'link>>, &'link PeOptions) =
        unsafe { (input_context.storage().retain_borrowed(objects), input_context.storage().retain_borrowed(opts)) };
    selection_facts.into_iter().for_each(|record| input_context.defer(move |par, _| record(par, objects)));
    // Released first, the archives' record joins the deferred one; worked out
    // beside the link, it took cores and memory bandwidth the link needs.
    let (archive_sender, late_archive_sender) =
        if opts.defer_incremental_record { (None, archive_sender) } else { (archive_sender, None) };
    let names = symbol_names.map(|names| &**unsafe { input_context.storage().retain_borrowed(names) });
    let mut linked = bald_execution::threads::scope(|scope| -> Result<_> {
        if let Some(sender) = archive_sender {
            let (paths, datas, delay_load) = ((&paths[..], &whole_archives), &datas, &pe_args.delay_load);
            let auto_import = opts.auto_import;
            scope.spawn(move || {
                #[expect(
                    clippy::disallowed_methods,
                    reason = "a root: the archives' record is made on a thread of its own"
                )]
                let record = bald_par::Par::enter(|par| {
                    bald_pe_incr_archive::record(par, paths, datas, delay_load, auto_import, auto_import_linear)
                });
                let _ = sender.send(record);
            });
        }
        let images = if mapped_output {
            ImageDestination::Direct(&map_output)
        } else if overlap_image {
            ImageDestination::Alongside(&write_image, MAX_PARALLEL_IMAGE_BYTES)
        } else {
            ImageDestination::Buffered
        };
        let Some(path) = &pe_args.pdb else {
            return link_timed(par, objects, (&imports, names), opts, timer, images, None);
        };
        // Mapped and faulted in as its size becomes known (Windows).
        let pdb = bald_output_early_map::pdb::PdbOutput::new(path, output_transaction);
        // GNU ld warns about a PDB it cannot create and keeps the image.
        let gnu = !pe_args.lld_link && !ld_lld;
        let mut write_pdb = |size, populate: &mut dyn FnMut(&mut [u8]) -> Result<()>| {
            let mut populated = false;
            match pdb.write(par, size, &mut |bytes| {
                populated = true;
                populate(bytes)
            }) {
                Err(error) if gnu && !populated => {
                    diagnostics.warn(format_args!("{error:#}"));
                    // Whatever else the PDB's writer records still happens.
                    populate(&mut vec![0; size])
                }
                result => result,
            }
        };
        let hint = |par: &bald_par::Par, lower| pdb.hint(par, lower);
        let early = |par: &bald_par::Par, size, run: &mut dyn FnMut(Option<&dyn bald_pdb_model::OutputStream>)| {
            pdb.stream(par, size, run);
        };
        let mut write_stripped = pe_args.pdb_stripped.as_ref().map(|path| {
            move |size, populate: &mut dyn FnMut(&mut [u8]) -> Result<()>| {
                bald_output_io::write_pdb_artifact(par, path, size, output_transaction, populate)
                    .with_context(|| format!("cannot create stripped PDB file {}", path.display()))
            }
        });
        let writers = bald_pdb_model::OutputWriters {
            size_hint: &hint,
            early: &early,
            full: &mut write_pdb,
            stripped: write_stripped.as_mut().map(|writer| writer as &mut bald_pdb_model::OutputWriter<'_>),
        };
        let linked = link_timed(par, objects, (&imports, names), opts, timer, images, Some(writers))?;
        if common.stats {
            let _ = writeln!(std::io::stderr(), "bald: PDB pages faulted in ahead: {} MiB", pdb.faulted() >> 20);
        }
        Ok(linked)
    })
    // A failed link still reports what loading found, as lld-link and
    // link.exe do: a library for another machine explains undefined symbols.
    .inspect_err(|_| warnings.iter().for_each(|warning| diagnostics.warn(format_args!("{warning}"))))?;
    timer.phase("pe-link");
    if let Some(reuse) = &opts.replan {
        // The deferred record adds to the store: it saves it once done.
        if matches!(linked.recording, bald_pe_write_plan::Recording::Ready(_)) {
            reuse.save();
        }
        if common.stats {
            reuse.report();
        }
    }
    let warnings: Vec<bald_pe_warning::Warning> = warnings
        .into_iter()
        .chain(linked.warnings.clone())
        .filter(|warning| {
            !pe_args.ignore_missing_debug() || !matches!(warning, bald_pe_warning::Warning::MissingDebug { .. })
        })
        .collect();
    for warning in &warnings {
        diagnostics.warn(format_args!("{warning}"));
    }
    if let Some(cache) = input_context.cache_read().cache_path() {
        bald_pe_relink_warnings::save(cache, &[directive_warnings, warnings].concat());
    }
    if let Some(path) = &pe_args.full_path_rsp {
        let response = bald_pe_write_types::full_path_rsp(response_paths.as_deref().unwrap_or_default());
        bald_output_io::write_artifact(par, path, &response, output_transaction)
            .with_context(|| format!("cannot create {}", path.display()))?;
    }
    if pe_args.manifest_side_by_side
        || (request.implicit_manifest()
            && objects.iter().any(|object| {
                object
                    .directive_values(bald_coff_directive_option::DirectiveOption::ManifestDependency)
                    .next()
                    .is_some()
            }))
    {
        let path = request.manifest_path();
        let manifest = resources::default_manifest(objects, pe_args)?;
        bald_output_io::write_artifact(par, &path, manifest.as_bytes(), output_transaction)
            .with_context(|| format!("cannot create manifest {}", path.display()))?;
    }
    if let Some(map) = linked.map.as_deref().filter(|_| request.print_map) {
        std::io::Write::write_all(&mut std::io::stdout().lock(), map)?;
    }
    for (map, paths) in [(&linked.map, lld_map_files), (&linked.msvc_map, msvc_map_files)] {
        for path in paths.iter().filter(|_| map.is_some()) {
            bald_output_io::write_artifact(par, path, map.as_deref().unwrap(), output_transaction)
                .with_context(|| format!("cannot create map file {}", path.display()))?;
        }
    }
    if let (Some(path), Some(rvas)) = (&pe_args.base_file, &linked.base_relocations) {
        let bytes: Vec<u8> = rvas.iter().flat_map(|rva| rva.to_le_bytes()).collect();
        bald_output_io::write_artifact(par, path, &bytes, output_transaction)
            .with_context(|| format!("cannot create base file {}", path.display()))?;
    }
    if let Some(path) = &pe_args.output_def {
        bald_output_io::write_artifact(
            par,
            path,
            &if pe_args.lld_output_def || ld_lld {
                bald_pe_implib::image_def::definition_file(&linked.exports, &linked.image)
            } else {
                let mut file = driver_definition_file(
                    definition_name,
                    dll.then_some(opts.image.dll_name.as_slice()),
                    &linked.exports,
                    (!lld).then_some(pe_args.leading_underscore.unwrap_or(i386)),
                    opts.image.base,
                );
                // GNU repeats the input .def's other statements after LIBRARY.
                if let Some(definition) = module_definition.as_ref().filter(|_| !pe_args.lld_link) {
                    let at = if file.starts_with(b"LIBRARY") || file.starts_with(b"NAME") {
                        file.iter().position(|&b| b == b'\n').map_or(file.len(), |n| n + 1)
                    } else {
                        0
                    };
                    file.splice(at..at, definition.gnu_output_def_header());
                }
                file
            },
            output_transaction,
        )
        .with_context(|| format!("cannot create definition file {}", path.display()))?;
    }
    if let Some(path) = out_implib
        && (dll || !linked.exports.is_empty())
    {
        let bytes = if lld {
            let mingw = pe_args.stdcall.mingw || ld_lld;
            lld_link_import_library(opts.image.machine, &import_name, &linked.exports, mingw)?
        } else {
            let modules = bald_pe_option_files::implib_modules(objects, &pe_args.excluded_modules);
            let extras = bald_pe_implib::GnuExtras {
                objects: &modules,
                compat: pe_args.compat_implib,
                leading_underscore: pe_args.leading_underscore.unwrap_or(i386),
            };
            bald_pe_implib::gnu_import_library(opts.image.machine, &opts.image.dll_name, &linked.exports, extras)?
        };
        // LLD's MinGW driver always links with -incremental, which leaves an
        // import library of the same contents alone, and its users up to date.
        let keep = incremental || pe_args.debug || ld_lld;
        if !keep || bald_input_cache_io::read_regular(path).ok().as_deref() != Some(bytes.as_slice()) {
            bald_output_io::write_artifact(par, path, &bytes, output_transaction)
                .with_context(|| format!("cannot create import library {}", path.display()))?;
        }
    }
    let image_file = image_file.into_inner();
    let published = linked.image.publish_to(image_file.as_ref());
    if !published.with_context(|| format!("cannot write {}", output.display()))? && (!overlap_image || mapped_output) {
        bald_output_io::write_file(
            par,
            output,
            &linked.image,
            output_transaction,
            bald_output_io::OutputMode::Executable,
        )?;
    }
    if let Some(digests) = bald_input_cache_state::output_digests(input_context.cache_read()) {
        digests.note_written(par, output, &[&linked.image]);
    }
    use bald_pe_write_plan::Recording;
    let pending = match linked.recording {
        Recording::Deferred(pending) => Recording::Deferred((pending, linked.image, imports)),
        Recording::Ready(recorded) => {
            if linked.image.is_mapped() {
                output_transaction.hold_mapping(Box::new(linked.image));
            }
            Recording::Ready(recorded)
        }
    };
    let retained = (input_context.cache_read().cache_path())
        .map(|cache| (output.to_path_buf(), bald_pe_driver_relink_commit::kept_sides(request), cache.to_path_buf()));
    // A new hash's links begin in full, so patches need not look for old ones.
    let from_rustc = retained.is_some()
        && paths.iter().any(|path| bald_output_retain::driven_by_rustc(std::iter::once(&*native_name(path))));
    let delay_load = &opts.delay_load;
    let late_archives = late_archive_sender
        .filter(|_| matches!(pending, Recording::Deferred(_)))
        .map(|sender| (sender, (paths, whole_archives), datas));
    input_context.defer_before_cache(move |par, context| {
        if let Some((sender, paths, datas)) = late_archives {
            let _ = sender.send(bald_pe_incr_archive::record(
                par,
                (&paths.0, &paths.1),
                &datas,
                delay_load,
                auto_import,
                auto_import_linear,
            ));
        }
        let recorded = match pending {
            Recording::Deferred((pending, image, imports)) => {
                let recorded = pending(par, opts, &imports, &image);
                if let Some(reuse) = &opts.replan {
                    reuse.save();
                }
                recorded
            }
            Recording::Ready(recorded) => recorded,
        };
        let bald_pe_write_plan::Recorded { incremental: patch, state } = recorded;
        if state.is_some() || patch.is_some() {
            let root = bald_input_cache_format::CodeRoot::pe_generation(generation);
            context.cache_recorder().record_code_root(root);
        }
        let saved = state.map(|s| {
            relink_files::save_state(context, s.bytes, s.uses.as_ref().map(|t| t.as_wire()), patch.as_deref())
        });
        if let (Some(bytes), None | Some(Ok(false) | Err(_))) = (&patch, saved) {
            relink_files::save_patch(context, bytes);
        }
        if patch.is_some()
            && let Some((output, sides, cache)) = retained
        {
            context.defer(move |par, _| {
                bald_pe_driver_relink_commit::retain_outputs(par, &output, &sides, &cache);
                if from_rustc {
                    bald_output_superseded::sweep(&output, &cache);
                }
            });
        }
    });
    timer.phase("pe-write");
    Ok(())
}
/// A COFF object of one section, `.CRT$XCV` (after the C++ initializers'
/// `.CRT$XCU`, before the table's end), of 32 null entries.
fn spare_initializers(machine: u16) -> Vec<u8> {
    const ENTRIES: u32 = 32;
    let i386 = machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let raw = ENTRIES * if i386 { 4 } else { 8 };
    let mut out = Vec::new();
    out.extend_from_slice(&machine.to_le_bytes());
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(60 + raw).to_le_bytes());
    out.extend_from_slice(&u32::from(i386).to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(b".CRT$XCV");
    for value in [0, 0, raw, 60, 0, 0] {
        out.extend_from_slice(&value.to_le_bytes());
    }
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(if i386 { 0x4030_0040u32 } else { 0x4040_0040 }).to_le_bytes());
    out.resize(out.len() + raw as usize, 0);
    if i386 {
        out.extend_from_slice(b"@feat.00");
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&0xffffu16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&[3, 0]);
    }
    out.extend_from_slice(&4u32.to_le_bytes());
    out
}
