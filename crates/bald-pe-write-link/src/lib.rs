use bald_pe_write_image as image;
pub mod parallel;
use anyhow::Result;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_image_layout::{layout, symbols};
use bald_pe_image_metadata::metadata;
use bald_pe_image_relocations::relocations;
use bald_pe_pseudo_reloc as pseudo_reloc;
use bald_pe_script_placement as script;
use bald_pe_section_plan::attributes as section_attributes;
use bald_pe_security as security;
use bald_pe_write_exports::ExportOptions;
use bald_pe_write_headers::{HeaderInputs, write_headers};
use bald_pe_write_plan::{
    ImageTarget, ImageWriter, LinkOutput, PeOptions, PendingRecord, Recorded, RecordedState, Recording,
};
use bald_pe_write_prepare::{PrepareOptions, prepare_timed};
use bald_pe_write_types::SyntheticOptions;
use parallel::alongside_image;
/// Link without a PDB writer; optionally write bounded images while recording the next patch.
pub fn link_with_pdb_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    image_writer: Option<(&ImageWriter<'_>, usize)>,
) -> Result<LinkOutput<'a>> {
    let images = image_writer.map_or(ImageDestination::Buffered, |(w, n)| ImageDestination::Alongside(w, n));
    link_output(par, objects, (imports, names), opts, Some(timer), None, images, RelocPass::INITIAL)
}
/// Link without a PDB writer, building the image in the output file `target` maps.
pub fn link_into_output_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    target: &ImageTarget<'_>,
) -> Result<LinkOutput<'a>> {
    let images = ImageDestination::Direct(target);
    link_output(par, objects, (imports, names), opts, Some(timer), None, images, RelocPass::INITIAL)
}
/// Link while writing the PDB through a caller-owned output transaction.
pub fn link_with_pdb_output_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    pdb: bald_pdb_model::OutputWriters<'_, '_>,
) -> Result<LinkOutput<'a>> {
    link_output(
        par,
        objects,
        (imports, names),
        opts,
        Some(timer),
        Some(pdb),
        ImageDestination::Buffered,
        RelocPass::INITIAL,
    )
}
/// Write bounded images and PDBs to distinct destinations; the caller writes larger images later.
/// Both writers finish before return, including on failure, so rollback is safe.
/// A pool of its own for a large type merge, which overlaps section planning:
/// two thirds of this pool's width, below normal priority. In one shared
/// pool, planning's parallel loops waited on the merge tasks their threads
/// stole (DuckDB's COMDAT pass took 120 ms, not 11); at normal priority the
/// merge's threads crowded planning's. Windows only, where it was measured:
/// DuckDB, CMake and Blender links 7-12% faster, uv's (merge-bound) within
/// noise. A small merge (ripgrep's 33 MiB) keeps the shared pool.
/// Inputs below this hash quickly enough that a pool of their own costs more.
const IDENTITY_AHEAD_MIN: usize = 64 << 20;

/// For the ahead-of-time GUID identity: page faults on mapped files stop
/// scaling past about eight threads; below normal priority, as the type merge.
fn identity_pool() -> Option<rayon::ThreadPool> {
    let width = (rayon::current_num_threads() / 4).clamp(1, 8);
    bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(width).start_handler(|_| {
        bald_execution::lower_thread_priority();
    }))
    .ok()
}

/// What one compiler PDB an object's types name counts for in
/// `background_pool`: the merge reads its types, not the object's.
const TYPE_SERVER_BYTES: usize = 8 << 20;

fn background_pool(sources: &[bald_pdb_model::TypeSource<'_>]) -> Option<rayon::ThreadPool> {
    let bytes = sources.iter().map(|source| source.types.len()).fold(0usize, usize::saturating_add);
    // /Zi objects hold only a reference to their compiler PDB. Merged in the
    // link's own pool, O3DE's 145 of them (1.8 GB) held up COMDAT selection,
    // whose joins stole the merge's long jobs.
    let servers: rustc_hash::FxHashSet<[u8; 16]> =
        sources.iter().filter_map(|source| bald_pe_pdb::type_server_guid(source.types)).collect();
    let bytes = bytes.saturating_add(servers.len().saturating_mul(TYPE_SERVER_BYTES));
    if !cfg!(windows) || bytes < 128 << 20 {
        return None;
    }
    let width = (rayon::current_num_threads() * 2 / 3).max(1);
    bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(width).start_handler(|_| {
        bald_execution::lower_thread_priority();
    }))
    .ok()
}

pub fn link_with_outputs_timed<'a, const MAX_IMAGE_BYTES: usize>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    pdb: bald_pdb_model::OutputWriters<'_, '_>,
    image_writer: &ImageWriter<'_>,
) -> Result<LinkOutput<'a>> {
    let images = ImageDestination::Alongside(image_writer, MAX_IMAGE_BYTES);
    link_output(par, objects, (imports, names), opts, Some(timer), Some(pdb), images, RelocPass::INITIAL)
}
#[derive(Clone, Copy)]
enum ImageDestination<'a> {
    Buffered,
    Direct(&'a ImageTarget<'a>),
    Alongside(&'a ImageWriter<'a>, usize),
}

impl ImageDestination<'_> {
    fn retry(self) -> Self {
        // Direct output was mapped for the previous size.
        match self {
            Self::Direct(_) => Self::Buffered,
            Self::Buffered | Self::Alongside(..) => self,
        }
    }
}

struct RelocPass {
    size: u64,
    attempt: u8,
}
impl RelocPass {
    const INITIAL: Self = Self { size: 12, attempt: 0 };
    fn retry(self, size: u64) -> Result<Self> {
        anyhow::ensure!(self.attempt < 8, "PE script relocation sizes do not converge");
        Ok(Self { size, attempt: self.attempt + 1 })
    }
}
#[expect(clippy::too_many_arguments, reason = "bounded script layout convergence")]
fn link_output<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: Option<&mut bald_timing::Timer>,
    pdb_writer: Option<bald_pdb_model::OutputWriters<'_, '_>>,
    images: ImageDestination<'_>,
    pass: RelocPass,
) -> Result<LinkOutput<'a>> {
    // A scope around the whole link, so the PDB's type merge can run on
    // until the PDB needs it, not only beside section planning.
    bald_execution::threads::scope(|background| {
        link_output_in(par, background, objects, (imports, names), opts, timer, pdb_writer, images, pass)
    })
}

/// The merged types of a link's PDB, merging still or merged.
enum PendingTypes<'scope, 'a> {
    Merged(Result<bald_pe_pdb::PreparedTypes<'a>>),
    Merging(bald_execution::threads::Join<'scope, Result<bald_pe_pdb::PreparedTypes<'a>>>),
}

impl<'a> PendingTypes<'_, 'a> {
    fn wait(self) -> Result<bald_pe_pdb::PreparedTypes<'a>> {
        match self {
            Self::Merged(types) => types,
            Self::Merging(merging) => {
                if !merging.is_finished() {
                    // Its below-normal workers would otherwise wait out the link's own.
                    bald_execution::raise_lowered_threads();
                }
                merging.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "bounded script layout convergence")]
fn link_output_in<'a, 'scope, 'w: 'scope, 'x: 'scope>(
    par: &bald_par::Par,
    background: &bald_execution::threads::Threads<'scope, '_>,
    objects: &'a [CoffObject<'a>],
    (imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    mut timer: Option<&mut bald_timing::Timer>,
    pdb_writer: Option<bald_pdb_model::OutputWriters<'w, 'x>>,
    images: ImageDestination<'_>,
    pass: RelocPass,
) -> Result<LinkOutput<'a>>
where
    'a: 'scope,
{
    let mut phase = |name: &str| {
        if let Some(timer) = timer.as_deref_mut() {
            timer.phase(name);
        }
    };
    anyhow::ensure!(
        !(opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64
            && (opts.image.fixed || !opts.image.dynamic_base)),
        "/FIXED and /DYNAMICBASE:NO are not compatible with ARM64"
    );
    let section_overrides = section_attributes::Overrides::collect(objects)?;
    let gnu_default_layout =
        opts.gnu_ld && opts.script_sections.as_ref().is_none_or(|script| !script.inserts.is_empty());
    let prepare_options = PrepareOptions {
        gnu_default_layout,
        script_sections: opts.script_sections.as_ref(),
        image_base: opts.image.base,
        command_absolute_values: &opts.command_absolute_values,
        reuse: opts.replan.as_deref(),
        one_hop_alternates: !opts.gnu_ld,
        gnu_ld: opts.gnu_ld,
        fixed: opts.image.fixed,
        demangle: !opts.no_map_demangle,
        mingw_driver: !opts.lld_link,
        safe_seh: opts.safe_seh,
        duplicate_weak: opts.duplicate_weak,
        msvc_weak: opts.msvc_weak,
        strict_msvc_absolutes: opts.strict_msvc_absolutes,
        entry: &opts.image.entry,
        slotted: opts.incremental.then_some(opts.incremental_inputs.as_ref()).flatten(),
        gc_entry: opts.gc_sections.then_some(opts.image.entry.as_str()),
        icf: opts.icf,
        call_graph: bald_pe_section_plan::CallGraphOptions {
            enabled: !opts.no_call_graph_profile_sort,
            named: &opts.call_graph_order,
            named_file: opts.call_graph_order_file,
            order: &opts.order,
            print_symbol_order: opts.print_symbol_order.as_deref(),
        },
        discovery: bald_pe_section_discovery::DiscoveryOptions {
            gnu_ld: opts.gnu_ld,
            guard_cf: opts.guard_cf,
            lld_link: opts.stdcall.msvc,
            mingw: !opts.stdcall.msvc || opts.stdcall.mingw,
            mingw_names: opts.mingw_section_names,
            force_multiple: opts.force_multiple || opts.allow_multiple_definition,
            warn_multiple: opts.force_multiple,
        },
        delay_load: (&opts.delay_load, opts.delay_unload),
        validation: bald_pe_write_validate::ValidationOptions {
            machine: opts.image.machine,
            file_alignment: opts.image.file_alignment,
            section_alignment: opts.image.section_alignment,
            stack_reserve: opts.image.stack_reserve,
            stack_commit: opts.image.stack_commit,
            heap_reserve: opts.image.heap_reserve,
            heap_commit: opts.image.heap_commit,
        },
        exports: ExportOptions {
            requests: &opts.exports,
            all_symbols: opts.export_all_symbols
                || (opts.auto_export_all
                    && opts.exports.is_empty()
                    && objects.iter().all(|o| {
                        o.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_none()
                    })),
            filter: bald_pe_auto_export::filter::AutoExportFilter {
                raw_symbols: Some(&opts.excluded_raw_symbols),
                lld: !opts.gnu_ld,
                eager_members: Some(&opts.auto_export_eager_members),
                symbols: &opts.excluded_symbols,
                symbol_set: opts.excluded_symbol_set.as_ref(),
                excluded_bytes: &opts.excluded_bytes,
                libraries: &opts.excluded_libraries,
                modules: &opts.excluded_modules,
                version_script: opts.version_script.as_ref(),
                i386: if opts.gnu_ld {
                    opts.leading_underscore.unwrap_or(opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386)
                } else {
                    opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386
                },
                no_default_excludes: opts.no_default_excludes,
            },
            dll_name: &opts.image.dll_name,
            stdcall: opts.stdcall,
        },
        synthetics: SyntheticOptions {
            ex_dll_characteristics: opts.ex_dll_characteristics.encoded(opts.cet_compat),
            build_id: opts.build_id,
            build_id_guid: opts.build_id_guid,
            gnu_debug_directory: opts.gnu_debug_directory,
            debug_record: opts.debug_record,
            separate_debug_directory: opts.separate_debug_directory,
            guard_cf: opts.guard_cf,
            function_pad_min: opts.function_pad_min,
            timestamp: if opts.gnu_ld { 0 } else { opts.timestamp },
            machine: opts.image.machine,
            section_alignment: opts.image.section_alignment,
            pdb_path: opts.pdb_path.as_deref(),
            repro: opts.repro,
            force_unresolved: opts.force_unresolved,
            section_layout: &opts.section_layout,
            tail_reserves: opts.incremental && opts.incremental_inputs.is_some(),
        },
        names,
    };
    // Type graphs need no output addresses. Overlap their merge with COMDAT, GC and layout planning, joining
    // before either result is consumed. Error selection still prefers section planning. Small links gain too:
    // SQLite's MSVC link (240 KB of types) merged them in 1.1 ms after planning, all of it on the critical path.
    let mut type_sources = if opts.pdb_path.is_some() && rayon::current_num_threads() > 1 {
        // Of the objects the PDB has modules for (`pdb_hidden_objects`).
        let hidden = bald_pe_write_types::pdb_hidden_objects(objects.iter().map(|o| o.name.as_str()));
        metadata::type_sources(par, &objects[hidden..], !opts.gnu_symbols)?
    } else {
        Vec::new()
    };
    // A /Zi object's types are only its LF_TYPESERVER2 reference: they too
    // are read and merged beside planning, from the compiler PDB it names.
    let parallel_types = type_sources.iter().any(|source| !source.types.is_empty());
    // The PDB's GUID hashes every input whole (`codeview_guid_and_digests`), first-touching most
    // mapped input pages. Section planning needs it only once COMDAT, GC and ICF planning are done,
    // so a large link works it out beside them (`bald_pe_guid::ahead`).
    let input_bytes = objects.iter().map(|object| object.data.len()).fold(0usize, usize::saturating_add);
    let identity = (opts.pdb_path.is_some() && input_bytes >= IDENTITY_AHEAD_MIN)
        .then(|| bald_pe_guid::ahead::register(bald_pe_write_plan::identity_key(objects)));
    let prepared = bald_execution::threads::scope(|ahead| -> Result<_> {
        if let Some(ticket) = &identity {
            ahead.spawn(move || {
                let work = || ticket.work(&|index| bald_pe_write_plan::coff_content_digest(&objects[index]));
                #[expect(clippy::disallowed_methods, reason = "a root: the GUID digests' own background pool")]
                let pooled =
                    || identity_pool().map_or_else(work, |pool| drop(bald_par::Par::broadcast(&pool, |_, _| work())));
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(pooled)).unwrap_or_else(|_| ticket.fail());
            });
        }
        Ok(if parallel_types {
            // The merged records bound the PDB's size from below as soon as
            // they exist, which is usually well before planning is done: the
            // PDB's pages can be faulted in during planning's narrow phases.
            let size_hint = pdb_writer.as_ref().map(|writers| writers.size_hint);
            let merge = move |par: &bald_par::Par, sources: &[bald_pdb_model::TypeSource<'a>]| {
                let types = bald_pe_pdb::prepare_types_with_servers(
                    par,
                    sources,
                    opts.type_server_dir.as_deref(),
                    &opts.type_server_inputs,
                    opts.ifcs.as_deref(),
                );
                if let (Some(hint), Ok(types)) = (size_hint, &types) {
                    hint(par, types.stream_bytes());
                }
                types
            };
            match background_pool(&type_sources) {
                // Merged on, below normal priority, until the PDB needs the
                // types: Clang's link otherwise waited 20-55 ms for them here.
                Some(pool) => {
                    let sources = std::mem::take(&mut type_sources);
                    #[expect(
                        clippy::disallowed_methods,
                        reason = "a root: the type merge's own background pool, started from its own thread"
                    )]
                    let types = background.spawn(move || bald_par::Par::install(&pool, |par| merge(par, &sources)));
                    let sections =
                        prepare_timed(par, objects, imports, prepare_options, &section_overrides, &mut phase);
                    (sections?, Some(PendingTypes::Merging(types)))
                }
                None => {
                    let (types, sections) = par.join(
                        |par| merge(par, &type_sources),
                        |par| prepare_timed(par, objects, imports, prepare_options, &section_overrides, &mut phase),
                    );
                    (sections?, Some(PendingTypes::Merged(types)))
                }
            }
        } else {
            (prepare_timed(par, objects, imports, prepare_options, &section_overrides, &mut phase)?, None)
        })
    })?;
    drop(identity);
    let (mut prepared, prepared_types) = prepared;
    phase("pe-sections");
    bald_pe_guid_policy::apply(prepared.debug_plan.as_mut(), opts);
    bald_pe_gnu_symbols::reserve(&mut prepared, objects, opts);
    let mut security = security::reserve(par, objects, &mut prepared, opts)?;
    // A patch can introduce new output sections, which would have to consult
    // the original directives. Exact relinks still reuse the output.
    let reserve = !section_overrides.has_alignment() && prepared.native_candidate(opts, objects);
    let pseudo_relocs = pseudo_reloc::reserve(par, objects, &mut prepared, opts, reserve)?;
    let candidate = reserve
        .then(|| RecordCandidate::check(pseudo_relocs.loader(), objects.iter().map(|o| o.name.as_str())))
        .flatten();
    let local_imports = bald_pe_local_imports::reserve(par, objects, &mut prepared, imports, !opts.gnu_symbols)?;
    if opts.incremental
        && let Some(slotted) = &opts.incremental_inputs
    {
        bald_pe_incr_reserve::reserve(par, objects, &mut prepared, slotted, &opts.incremental_reserve_scales);
    }
    // Keep constructor tables after the pseudo-relocation range in .rdata.
    // Late merges preserve reserved list sentinels and their symbol coordinates.
    if gnu_default_layout {
        prepared.deferred_merges.push((b".CRT", b".rdata"));
        for name in [b".ctors".as_slice(), b".dtors"] {
            prepared.deferred_merges.push((name, b".rdata"));
        }
        prepared.deferred_merges.push((b".fini", b".text"));
    }
    bald_pe_directory_merge::apply_objects(
        par,
        &mut prepared,
        &opts.section_layout,
        objects,
        if opts.stdcall.msvc { 32 } else { 16 },
    )?;
    if gnu_default_layout {
        bald_pe_write_prepare::synthetics::order_gnu_sections(&prepared.outsecs, &mut prepared.order);
    }
    let scripted_reloc = bald_pe_script_synthetic::reloc_needed(opts);
    // GNU ld drops a script's .reloc that no base relocation fills.
    if scripted_reloc && pass.size > 0 {
        bald_pe_script_synthetic::reserve_reloc(&mut prepared, pass.size);
    }
    script::place(&mut prepared, objects, opts)?;
    if opts.gnu_ld {
        for section in &mut prepared.outsecs {
            let (set, clear) = match section.name.as_slice() {
                b".text" => (0x60000020, if opts.writable_text { 0 } else { 0x80000000 }),
                b".data" | b".CRT" => (0xc0000040, 0),
                b".bss" => (0xc0000080, 0),
                b".tls" => (0xc0000040, 0),
                b".rdata" | b".idata" | b".edata" | b".pdata" | b".xdata" | b".rsrc" => (0x40000040, 0x80000000),
                b".reloc" => (0x42000040, 0x80000000),
                b".arch" => (0x42400040, 0x80000000),
                _ => (0, 0),
            };
            section.chars = (section.chars | set) & !clear;
        }
    }
    pseudo_relocs.writable_loader_sections(&mut prepared);
    // GNU ld's `-N`: a `.text` the program may write.
    if opts.writable_text {
        for section in &mut prepared.outsecs {
            if section.name == b".text" {
                section.chars |= bald_coff_types::IMAGE_SCN_MEM_WRITE;
            }
        }
    }
    phase("pe-security-reserve");
    let reloc_alignment = section_overrides.apply_alignment(&mut prepared.outsecs);
    let mut image_layout = script::layout(
        par,
        &mut prepared,
        bald_pe_write_headers::pe_offset_for(opts.dos_stub.as_deref(), opts.gnu_ld),
        opts.replan.as_deref(),
        opts,
        objects,
    )?;
    if section_overrides.has_alignment() && (!opts.section_starts.is_empty() || opts.script_sections.is_some()) {
        section_overrides.check_explicit_addresses(&prepared.outsecs)?;
    }
    if let Some(alignment) = reloc_alignment {
        anyhow::ensure!(
            image_layout.explicit_reloc.is_none_or(|rva| rva.is_multiple_of(alignment)),
            "PE relocation section address is not a multiple of /SECTION ALIGN"
        );
        image_layout.reloc_alignment = alignment;
    }
    bald_pe_write_native_imports::refresh(objects, &mut prepared);
    // Resolved symbols keep borrowing the names, as the next patch's
    // deferred record may: only /FORCE:UNRESOLVED lists any to keep.
    let forced_roots: &'a [_] = Box::leak(
        bald_pe_unresolved::roots(
            &prepared,
            (!opts.image.dll || opts.require_entry).then_some(opts.image.entry.as_str()),
            opts.force_unresolved,
        )
        .into_boxed_slice(),
    );
    let import_addresses = symbols::import_addresses(&prepared);
    let mut pseudo_owned = None;
    let mut symbols = symbols::resolve_with_synthetics(par, objects, opts, &prepared, |symbols| {
        pseudo_owned = pseudo_relocs.ownership(symbols, opts.gnu_symbols);
        bald_pe_gnu_symbols::define_all(par, symbols, objects, &prepared, &import_addresses, opts);
        script::define(symbols, objects, &prepared, opts, image_layout.headers_size)?;
        security.resolve(par, objects, &prepared, symbols, &import_addresses)
    })?;
    let mut warnings = std::mem::take(&mut prepared.warnings);
    warnings.append(&mut symbols.warnings);
    phase("pe-symbol-resolve");
    let mut ignored = Vec::new();
    let local_warnings = if opts.ignore_local_imports { &mut ignored } else { &mut warnings };
    local_imports.resolve(objects, &prepared, &mut symbols, local_warnings);
    bald_pe_unresolved::report(
        par,
        objects,
        &prepared,
        &mut symbols,
        (&import_addresses, imports),
        // `gnu_symbols`: a GNU-style link, which checks only what it keeps.
        (opts.force_unresolved, !opts.gnu_symbols, opts.gnu_ld, !opts.stdcall.msvc || opts.stdcall.mingw),
        forced_roots,
        &mut warnings,
    )?;
    if !prepared.merged.is_empty() {
        for definition in symbols.definitions.values_mut() {
            definition.out = prepared.canonical(definition.out);
        }
    }
    phase("pe-symbols");
    let entry_definition = symbols.definitions.get(opts.image.entry.as_bytes());
    if let Some((object, symbol)) = entry_definition.and_then(|definition| definition.source()) {
        let object = &objects[object];
        let symbol = &object.symbols[symbol];
        let section = &object.sections[symbol.section_number as usize - 1];
        let offset = if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_SECTION { 0 } else { symbol.value };
        anyhow::ensure!(
            offset < section.size_of_raw_data.max(section.virtual_size),
            bald_error::resolution(format!(
                "{}: entry symbol `{}` is outside its defining section",
                object.name, opts.image.entry
            ))
        );
    }
    // Room for the COFF symbol table appended last: at most every input's
    // symbol records and strings. Growing the full image copies all of it.
    let symbol_room = if opts.coff_symbols {
        (objects.iter())
            .map(|object| object.data.len().saturating_sub(object.header.pointer_to_symbol_table as usize))
            .sum()
    } else {
        0
    };
    let image_target = match images {
        ImageDestination::Direct(target) => Some(target),
        ImageDestination::Buffered | ImageDestination::Alongside(..) => None,
    };
    let mut file = image::build(par, &prepared, &image_layout, symbol_room, image_target)?;
    script::write(&mut file, objects, &prepared, opts, &symbols, image_layout.headers_size)?;
    bald_pe_directory_merge::zero_storage(par, &mut file, objects, &prepared)?;
    bald_pe_write_zero_fill::zero_code_storage(par, &mut file, objects, &prepared)?;
    let mut section_numbers = layout::section_numbers(&prepared)?;
    phase("pe-image-copy");
    // A patch that defines an executable's missing entry would leave the entry point at its fallback: record no re-placing state, so the
    // relink is in full. A DLL's entry is optional (none under /NOENTRY); a patch that defines a missing one links in full (`missing_entry`).
    let record = candidate.is_some_and(|candidate| {
        candidate.admit(entry_definition.is_some(), opts.image.dll, || {
            prepared.merged.is_empty()
                || bald_pe_incr_ordered_merges::ordered_renames(par, &prepared, objects, opts.gnu_ld)
        })
    });
    let interiors = record.then(|| bald_pe_incr_refs::InteriorTargets::new(objects.len()));
    let data_crcs = bald_pe_write_prepare::data_crcs::DataCrcs::for_debug(&prepared, objects);
    let relocation_options = bald_pe_incr_refs::RelocationOptions {
        machine: opts.image.machine,
        mingw: !opts.stdcall.msvc || opts.stdcall.mingw,
        gnu: opts.gnu_ld,
        fixed: opts.image.fixed,
        image_base: opts.image.base,
        data_crcs: data_crcs.as_ref(),
        interiors: interiors.as_ref(),
    };
    let mut relocated = relocations::apply(
        par,
        &mut file,
        objects,
        relocation_options,
        &pseudo_relocs,
        &prepared,
        &symbols,
        &import_addresses,
        &section_numbers,
    )?;
    let mut base_relocations = std::mem::take(&mut relocated.base_relocations);
    phase("pe-image-relocate");
    let i386 = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let i386_base = i386.then_some(opts.image.base);
    base_relocations.extend(image::write_imports(&mut file, &prepared, &import_addresses, i386_base)?);
    base_relocations.extend(metadata::write_delay_imports(
        &mut file,
        &prepared,
        &symbols,
        &import_addresses,
        opts.image.base,
    )?);
    base_relocations.extend(local_imports.write(&mut file, &prepared, &symbols, &import_addresses, opts.image.base)?);
    if scripted_reloc {
        let actual = bald_pe_write_reloc::build_reloc(par, &base_relocations)?.len() as u64;
        if actual != pass.size {
            let next = pass.retry(actual)?;
            drop(relocated);
            drop(file);
            drop(symbols);
            drop(prepared);
            return link_output(par, objects, (imports, names), opts, timer, pdb_writer, images.retry(), next);
        }
    }
    let reloc_layout = bald_pe_debug_layout::finish(
        par,
        &mut file,
        &mut prepared,
        &mut symbols,
        &mut section_numbers,
        if opts.image.fixed { &[] } else { &base_relocations },
        &mut relocated,
        bald_pe_debug_layout::Contexts {
            objects,
            options: relocation_options,
            pseudo_relocs: &pseudo_relocs,
            imports: &import_addresses,
            layout: &image_layout,
        },
    )?;
    security.write(&mut file, &prepared)?;
    pseudo_relocs.write(&mut file, &prepared, &symbols, &import_addresses)?;
    let import_directories = pseudo_relocs.import_directories(
        &mut file,
        &prepared,
        &symbols,
        &import_addresses,
        metadata::import_directories(&prepared, &import_addresses),
    )?;
    let load_config = if opts.gnu_ld { [0, 0] } else { security::load_config(&file, objects, &prepared, &symbols)? };
    let export_directory = metadata::write_exports(
        &mut file,
        &prepared,
        &symbols,
        &import_addresses,
        opts.image.base,
        opts.gnu_ld.then_some(opts.timestamp),
        opts.replan.as_deref(),
    )?;
    let base_file = opts.base_file.then(|| {
        let mut rvas: Vec<u64> = base_relocations.iter().map(|&(rva, _)| rva).collect();
        rvas.sort_unstable();
        rvas
    });
    relocations::finish_absolute_sections(&mut file, &relocated.absolute_sections, reloc_layout.directory[1] != 0);
    // The SECTION sentinel counts the image's sections, which a patch that adds `.reloc` or an output section would change even in objects it
    // leaves alone: an image with any relinks in full.
    let sentinels = !relocated.absolute_sections.is_empty();
    let exception_directory = metadata::exception_directory(par, &mut file, &prepared, opts.replan.as_deref())?;
    section_overrides.apply_permissions(&mut prepared.outsecs);
    let (tls_directory, tls_alignments) = metadata::tls(par, &mut file, objects, &prepared, &symbols, i386, record)?;
    let entry_definition = symbols.definitions.get(opts.image.entry.as_bytes());
    let entry_rva = match entry_definition
        .map(|definition| definition.rva)
        .or_else(|| relocations::entry_rva(&opts.image.entry, opts.image.base, &prepared, &symbols, &import_addresses))
    {
        Some(rva) => rva,
        None if opts.image.dll && opts.gnu_dll_only => {
            bald_pe_image_entry::fallback_entry(&prepared, opts, &mut warnings)?
        }
        None if opts.image.dll && !opts.require_entry => bald_pe_image_entry::numeric_entry(opts).unwrap_or(0),
        // An entry `/force:unresolved` leaves undefined is address 0, as
        // lld-link writes it: the RVA of 0, wrapping in 32 bits.
        None if opts.force_unresolved && opts.entry_fallback.is_none() => {
            opts.image.base.wrapping_neg() & u64::from(u32::MAX)
        }
        None if opts.image.dll => {
            return Err(bald_error::resolution(format!("undefined symbol: {}", opts.image.entry)));
        }
        None => bald_pe_image_entry::fallback_entry(&prepared, opts, &mut warnings)?,
    };
    let exports = if !opts.skip_export_metadata {
        metadata::exported_symbols(&prepared, &symbols, opts.gnu_ld)
    } else {
        Vec::new()
    };
    write_headers(
        &mut file,
        &HeaderInputs {
            options: bald_pe_write_headers::header_options(opts, opts.no_seh || security.no_seh(load_config[0] != 0)),
            dos_stub: opts.dos_stub.as_deref(),
            output_sections: &prepared.outsecs,
            section_order: &prepared.order,
            statement_only: &prepared.statement_only(),
            text_section: prepared.header_text_section(),
            entry_rva,
            image_end: reloc_layout.image_end,
            headers_size: image_layout.headers_size,
            reloc_rva: reloc_layout.directory[0],
            reloc_size: reloc_layout.directory[1],
            import_dirs: import_directories,
            delay_dir: prepared.delay_layout.map_or([0, 0], |layout| {
                [prepared.outsecs[layout.data.index()].rva, prepared.delay_plan.directory_size]
            }),
            exception_dir: exception_directory,
            export_dir: export_directory,
            tls_dir: tls_directory,
            load_config_dir: load_config,
            resource_dir: prepared.out_index.get(b".rsrc".as_slice()).map_or([0, 0], |id| {
                let section = &prepared.outsecs[id.index()];
                [section.rva, prepared.original_size(*id)]
            }),
            debug_dir: prepared.debug_plan.as_ref().map_or([0, 0], |debug| {
                [prepared.outsecs[debug.out.index()].rva + debug.directory_off, u64::from(debug.directory_size)]
            }),
        },
    )?;
    bald_pe_coff_symtab::append(
        par,
        &mut file,
        &bald_pe_coff_symtab::Inputs {
            objects,
            placements: &prepared.placements,
            outsecs: &prepared.outsecs,
            order: &prepared.order,
            section_numbers: &section_numbers,
            local_rvas: &symbols.local_rvas,
            definitions: &symbols.definitions,
            absolutes: &symbols.absolutes,
            unresolved: &symbols.unresolved,
            import_slots: &import_addresses.slots,
            import_thunks: &import_addresses.thunks,
            range_thunks: &prepared.arm64_range_thunks,
            symbols: opts.coff_symbols,
            tail_merge_strings: !prepared.gnu_ld,
            alias_publics: &symbols.alias_publics,
            referenced_only: !opts.gnu_symbols,
            discardable_long_names: !opts.gnu_symbols,
            warn_long_names: opts.warn_long_section_names,
            short_names: opts.short_section_names,
            discard_locals: opts.discard_local_symbols,
            retain: opts.retain_symbols.as_deref(),
        },
        &mut warnings,
    );
    image::finish(par, &mut file, objects, opts, &prepared, &symbols, &mut warnings);
    phase("pe-image");
    let (map, msvc_map) = bald_pe_map::maps(par, objects, imports, &prepared, &symbols, &import_addresses, opts);
    if opts.map_names.is_some() {
        phase("pe-map");
    }
    let image_writer = match images {
        ImageDestination::Alongside(writer, limit) => (file.len() <= limit).then_some(writer),
        ImageDestination::Buffered | ImageDestination::Direct(_) => None,
    };
    let interiors = interiors.map(bald_pe_incr_refs::InteriorTargets::into_targets).unwrap_or_default();
    // A link whose build is released first records the next patch's state
    // after that (`PendingRecord`); any other records it alongside the PDB.
    let defer = record && opts.defer_incremental_record;
    let (mut pdb, recorded) = bald_execution::threads::scope(|scope| -> Result<_> {
        // The re-placing state needs the PDB only for its modules' type
        // states: record the rest while the PDB is written.
        let recorded = (record && !defer).then(|| {
            scope.spawn(|| {
                #[expect(clippy::disallowed_methods, reason = "a root: the inputs are recorded on a thread of its own")]
                let inputs = bald_par::Par::enter(|par| {
                    bald_pe_write_record::record_inputs(
                        par,
                        objects,
                        imports,
                        opts,
                        (&prepared, &symbols, &import_addresses),
                        (&interiors, &tls_alignments, &security, sentinels),
                        &file,
                    )
                });
                inputs
            })
        });
        let build_pdb = || {
            let prepared_types = prepared_types.map(PendingTypes::wait).transpose()?;
            let pdb = metadata::pdb(
                par,
                objects,
                opts,
                &prepared,
                &symbols,
                (&import_addresses, imports),
                &section_numbers,
                &file,
                &mut phase,
                pdb_writer,
                prepared_types,
                data_crcs.as_ref(),
            );
            phase("pe-pdb");
            pdb
        };
        let pdb = if let Some(writer) = image_writer {
            alongside_image(par, |par| writer(par, &file), build_pdb)?
        } else {
            build_pdb()?
        };
        if image_writer.is_some() {
            phase("pe-image-write-wait");
        }
        let recorded = recorded.map(|handle| handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        Ok((pdb, recorded))
    })?;
    // Protect the selected loader root's Size against data-only patches.
    let protected = security::config_definition(objects, prepared.i386, &symbols).map(|def| {
        let section = &prepared.outsecs[def.out.index()];
        (section.file_off + def.rva - section.rva) as usize
    });
    let pseudo_state = if record { pseudo_relocs.snapshot(&prepared, pseudo_owned)? } else { None };
    let (patches, crcs) = (std::mem::take(&mut pdb.patches), std::mem::take(&mut pdb.crcs));
    // The PDB's module states and use counts are the next patch's alone:
    // worked out with the rest of its state.
    let tables = pdb.incremental.take();
    let recording: Recording<PendingRecord<'a>> = if defer {
        let pending = move |par: &bald_par::Par, opts: &PeOptions, imports: &[ShortImport], file: &[u8]| {
            let states = tables.as_ref().map_or_else(Vec::new, |tables| tables.states(par));
            let inputs = bald_pe_write_record::record_inputs(
                par,
                objects,
                imports,
                opts,
                (&prepared, &symbols, &import_addresses),
                (&interiors, &tls_alignments, &security, sentinels),
                file,
            );
            let pdb = (&patches[..], &states[..], &crcs[..]);
            let (incremental, state) = bald_pe_write_record::snapshot(
                par,
                Some(inputs),
                (objects, imports, opts),
                (&prepared, &symbols, &import_addresses),
                &section_numbers,
                (file, protected, pseudo_state),
                pdb,
            );
            let state =
                state.map(|bytes| RecordedState { bytes, uses: tables.as_ref().map(|tables| tables.uses(par)) });
            Recorded { incremental, state }
        };
        Recording::Deferred(Box::new(pending))
    } else {
        let states = tables.as_ref().map_or_else(Vec::new, |tables| tables.states(par));
        let (incremental, state) = bald_pe_write_record::snapshot(
            par,
            recorded,
            (objects, imports, opts),
            (&prepared, &symbols, &import_addresses),
            &section_numbers,
            (&file, protected, pseudo_state),
            (&patches, &states, &crcs),
        );
        let state = state.map(|bytes| RecordedState { bytes, uses: tables.as_ref().map(|tables| tables.uses(par)) });
        Recording::Ready(Recorded { incremental, state })
    };
    phase("pe-incremental-record");
    Ok(LinkOutput {
        recording,
        image: file,
        pdb: pdb.bytes,
        exports,
        map,
        msvc_map,
        base_relocations: base_file,
        warnings: [warnings, pdb.warnings].concat(),
    })
}

/// Only a loader-free image with distinct object names can reach the
/// post-layout checks. Lazy archive members may share the same name.
struct RecordCandidate;
impl RecordCandidate {
    fn check<'a>(loader: bool, mut names: impl Iterator<Item = &'a str>) -> Option<Self> {
        let mut seen = rustc_hash::FxHashSet::default();
        (!loader && names.all(|name| seen.insert(name))).then_some(Self)
    }
    fn admit(self, entry: bool, dll: bool, ordered_merges: impl FnOnce() -> bool) -> bool {
        (entry || dll) && ordered_merges()
    }
}

#[test]
fn recording_waits_for_the_loader_names_merges_and_entry() {
    assert!(RecordCandidate::check(true, ["main"].into_iter()).is_none());
    assert!(RecordCandidate::check(false, ["dup", "dup"].into_iter()).is_none());
    let candidate = || RecordCandidate::check(false, ["a", "b"].into_iter()).unwrap();
    assert!(!candidate().admit(false, false, || panic!("veto already known")));
    assert!(!candidate().admit(true, false, || false));
    assert!(candidate().admit(false, true, || true));
}
