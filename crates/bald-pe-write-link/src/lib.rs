use bald_pe_write_image as image;
pub mod parallel;
use anyhow::{Context as _, Result};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_image_layout::symbols;
use bald_pe_image_metadata::metadata;
use bald_pe_image_relocations::relocations;
use bald_pe_image_section_layout as layout;
use bald_pe_pseudo_reloc as pseudo_reloc;
use bald_pe_script_placement as script;
use bald_pe_section_plan::attributes as section_attributes;
use bald_pe_security as security;
use bald_pe_write_exports::ExportOptions;
use bald_pe_write_headers::{HeaderInputs, write_headers};
use bald_pe_write_plan::{
    ImagePart, ImageTarget, ImageWriter, LinkOutput, PeOptions, PendingRecord, Recorded, RecordedState, Recording,
};
use bald_pe_write_prepare::prepare_timed;
use parallel::alongside_image;

/// Link the image and optionally write PDBs through the caller's output transaction.
/// The writers finish before return, including on failure, so rollback is safe.
pub fn link_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    inputs: (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    images: ImageDestination<'_>,
    pdb: Option<bald_pdb_model::OutputWriters<'_, '_>>,
) -> Result<LinkOutput<'a>> {
    link_output(par, objects, inputs, opts, timer, pdb, images, RelocPass::INITIAL)
}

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
/// From this many bytes of types on, a PDB's file takes them as they are merged.
const STREAMED_MIN: usize = 64 << 20;

/// A pool of its own for a large type merge, which overlaps section planning:
/// two thirds of this pool's width, below normal priority. In one shared
/// pool, planning's parallel loops waited on the merge tasks their threads
/// stole (DuckDB's COMDAT pass took 120 ms, not 11); at normal priority the
/// merge's threads crowded planning's. Windows only, where it was measured:
/// DuckDB, CMake and Blender links 7-12% faster, uv's (merge-bound) within
/// noise. A small merge (ripgrep's 33 MiB) keeps the shared pool.
fn background_pool(sources: &[bald_pdb_model::TypeSource<'_>]) -> Option<rayon::ThreadPool> {
    let bytes = sources.iter().map(|source| source.types.len()).fold(0usize, usize::saturating_add);
    // /Zi objects hold only a reference to their compiler PDB. Merged in the
    // link's own pool, O3DE's 145 of them (1.8 GB) held up COMDAT selection,
    // whose joins stole the merge's long jobs.
    let servers: rustc_hash::FxHashSet<[u8; 16]> =
        sources.iter().filter_map(|source| bald_pdb_type_server::type_server_guid(source.types)).collect();
    let bytes = bytes.saturating_add(servers.len().saturating_mul(TYPE_SERVER_BYTES));
    let workers = rayon::current_num_threads();
    let width = if cfg!(windows) {
        if bytes < 128 << 20 || workers < 2 { 0 } else { (workers * 2 / 3).max(1) }
    } else {
        // Nothing lowers its threads' priority here, so they take only CPUs
        // the link's pool and the GUID's (`identity_pool`) leave idle.
        let idle = bald_execution::allowed_cpus().saturating_sub(workers + (workers / 4).clamp(1, 8));
        if bytes < 16 << 20 || workers < 2 || idle < workers / 2 { 0 } else { idle.min(workers) }
    };
    if width == 0 {
        return None;
    }
    bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(width).start_handler(|_| {
        bald_execution::lower_thread_priority();
    }))
    .ok()
}

#[derive(Clone, Copy)]
pub enum ImageDestination<'a> {
    /// Return the image for the caller to write.
    Buffered,
    /// Build the image in the output file mapped by the target.
    Direct(&'a ImageTarget<'a>),
    /// Write images up to the byte limit alongside PDB generation or patch
    /// recording. The caller writes larger images later.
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
    inputs: (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    timer: &mut bald_timing::Timer,
    pdb_writer: Option<bald_pdb_model::OutputWriters<'_, '_>>,
    images: ImageDestination<'_>,
    pass: RelocPass,
) -> Result<LinkOutput<'a>> {
    // A scope around the whole link, so the PDB's type merge can run on
    // until the PDB needs it, not only beside section planning.
    bald_execution::threads::scope(|background| {
        link_output_in(par, background, objects, inputs, opts, timer, pdb_writer, images, pass)
    })
}

/// The merged types of a link's PDB, merging still or merged.
enum PendingTypes<'scope, 'a> {
    Merged(Result<bald_pe_pdb_prepared::PreparedTypes<'a>>),
    Merging(bald_execution::threads::Join<'scope, Result<bald_pe_pdb_prepared::PreparedTypes<'a>>>),
}

impl<'a> PendingTypes<'_, 'a> {
    fn wait(self) -> Result<bald_pe_pdb_prepared::PreparedTypes<'a>> {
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
    timer: &mut bald_timing::Timer,
    pdb_writer: Option<bald_pdb_model::OutputWriters<'w, 'x>>,
    images: ImageDestination<'_>,
    pass: RelocPass,
) -> Result<LinkOutput<'a>>
where
    'a: 'scope,
{
    let mut phase = |name: &str| timer.phase(name);
    anyhow::ensure!(
        !(bald_coff_types::is_any_arm64(opts.image.machine) && (opts.image.fixed || !opts.image.dynamic_base)),
        "/FIXED and /DYNAMICBASE:NO are not compatible with ARM64"
    );
    let section_overrides = section_attributes::Overrides::collect(objects)?;
    let exports = ExportOptions {
        requests: &opts.exports,
        all_symbols: opts.export_all_symbols
            || (opts.auto_export_all
                && opts.exports.is_empty()
                && objects
                    .iter()
                    .all(|o| o.directive_values(bald_coff_directive_option::DirectiveOption::Export).next().is_none())),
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
            i386: opts.leading_underscore(),
            no_default_excludes: opts.no_default_excludes,
        },
        dll_name: &opts.image.dll_name,
        stdcall: opts.stdcall,
    };
    let mut prepare = |par: &bald_par::Par| {
        prepare_timed(par, objects, (imports, names), opts, exports, &section_overrides, &mut phase)
    };
    // Type graphs need no output addresses. Overlap their merge with COMDAT, GC and layout planning, joining
    // before either result is consumed. Error selection still prefers section planning. Small links gain too:
    // SQLite's MSVC link (240 KB of types) merged them in 1.1 ms after planning, all of it on the critical path.
    // One thread gains nothing, but a large PDB's GUID of its contents covers the types as they are hashed here.
    let mut type_sources = if opts.pdb_path.is_some() {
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
    let identity = (opts.pdb_path.is_some() && !opts.guid_of_pdb() && input_bytes >= IDENTITY_AHEAD_MIN)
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
            // The PDB's size can be told roughly as soon as the merged records
            // exist, which is usually well before planning is done: its pages
            // can be faulted in during planning's narrow phases.
            // Or a file takes streams as they are made, which needs no pages.
            let drafted = bald_pe_image_pdb::drafts_modules(objects, opts);
            let early = pdb_writer.as_ref().map(|writers| writers.early);
            let size_hint = pdb_writer
                .as_ref()
                .map(|writers| writers.size_hint)
                .filter(|_| !(drafted && cfg!(target_os = "linux")));
            let layout = bald_pe_pdb_prepared::Layout {
                input_bytes,
                page_size: opts.pdb_page_size,
                guid_of_contents: opts.guid_of_pdb(),
            };
            let merge = move |par: &bald_par::Par, sources: &[bald_pdb_model::TypeSource<'a>]| {
                let prepare = |par: &bald_par::Par, out: Option<&dyn bald_pdb_model::OutputStream>| {
                    bald_pe_pdb_prepared::prepare_types_with_servers(
                        par,
                        sources,
                        opts.type_server_dir.as_deref(),
                        &opts.type_server_inputs,
                        opts.ifcs.as_deref(),
                        &opts.type_facts,
                        drafted.then_some((layout, out)),
                    )
                };
                let bytes: usize = sources.iter().map(|source| source.types.len()).sum();
                let types = match early.filter(|_| drafted && bytes >= STREAMED_MIN) {
                    Some(early) => {
                        let mut types = None;
                        early(par, input_bytes, &mut |out| types = Some(prepare(par, out)));
                        types.expect("an early output runs its callback")
                    }
                    None => prepare(par, None),
                }?;
                if let Some(hint) = size_hint {
                    hint(par, types.bytes_ahead(layout));
                }
                Ok(types)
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
                    let sections = prepare(par);
                    (sections?, Some(PendingTypes::Merging(types)))
                }
                None => {
                    let (types, sections) = par.join(|par| merge(par, &type_sources), prepare);
                    (sections?, Some(PendingTypes::Merged(types)))
                }
            }
        } else {
            (prepare(par)?, None)
        })
    })?;
    drop(identity);
    let (mut prepared, prepared_types) = prepared;
    phase("pe-sections");
    bald_pe_guid_policy::apply(prepared.debug_plan.as_mut(), opts);
    bald_pe_gnu_symbols::reserve(&mut prepared, objects, opts);
    let ec = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC;
    let export_thunks =
        ec.then(|| bald_pe_arm64ec::ExportThunks::find(objects, &prepared, opts.image.entry.as_bytes()));
    let redirected = export_thunks.as_ref().map(bald_pe_arm64ec::ExportThunks::guarded);
    let mut security = security::reserve(par, objects, &mut prepared, opts, redirected)?;
    // An ARM64EC image's `.rdata` holds, as lld-link's, its local imports,
    // then its code map, then its pseudo-relocations.
    let early_local = (ec
        .then(|| bald_pe_local_imports::reserve(par, objects, &mut prepared, imports, !opts.gnu_symbols)))
    .transpose()?;
    let arm64ec = (export_thunks
        .map(|thunks| bald_pe_arm64ec::Image::reserve(objects, &mut prepared, thunks, imports)))
    .transpose()?;
    // A patch can introduce new output sections, which would have to consult
    // the original directives. Exact relinks still reuse the output.
    let reserve = !section_overrides.has_alignment() && prepared.native_candidate(opts, objects);
    let pseudo_relocs = pseudo_reloc::reserve(par, objects, &mut prepared, opts, reserve)?;
    let candidate = reserve
        .then(|| {
            RecordCandidate::check(
                pseudo_relocs.loader(),
                objects.iter().map(|o| (o.name.as_str(), o.origin.archive_name_len())),
            )
        })
        .flatten();
    let local_imports = match early_local {
        Some(local_imports) => local_imports,
        None => bald_pe_local_imports::reserve(par, objects, &mut prepared, imports, !opts.gnu_symbols)?,
    };
    if let Some(slotted) = opts.slotted_inputs() {
        let (scales, small) = (&opts.incremental_reserve_scales, opts.incremental_small_reserves);
        bald_pe_incr_reserve::reserve(par, objects, &mut prepared, slotted, scales, small);
    }
    // Keep constructor tables after the pseudo-relocation range in .rdata.
    // Late merges preserve reserved list sentinels and their symbol coordinates.
    if opts.gnu_default_layout() {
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
        opts.stdcall.common_alignment(),
    )?;
    if opts.gnu_default_layout() {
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
                b".data" => (0xc0000040, 0),
                b".bss" => (0xc0000080, 0),
                b".tls" => (0xc0000040, 0),
                b".rdata" | b".CRT" | b".idata" | b".edata" | b".pdata" | b".xdata" | b".rsrc" => {
                    (0x40000040, 0x80000000)
                }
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
    let import_addresses = (arm64ec.as_ref().and_then(|image| image.import_addresses(&prepared)))
        .unwrap_or_else(|| symbols::import_addresses(&prepared));
    let mut pseudo_owned = None;
    let mut symbols = symbols::resolve_with_synthetics(par, objects, opts, &prepared, |symbols| {
        pseudo_owned = pseudo_relocs.ownership(symbols, opts.gnu_symbols);
        bald_pe_gnu_symbols::define_all(par, symbols, objects, &prepared, &import_addresses, opts);
        define_build_id(symbols, &prepared);
        script::define(symbols, objects, &prepared, opts, image_layout.headers_size)?;
        if let Some(image) = &arm64ec {
            image.define(objects, &prepared, symbols)?;
        }
        let thunks =
            (arm64ec.as_ref().filter(|_| opts.guard_cf)).map(|image| image.guard_thunks(&prepared)).unwrap_or_default();
        security.resolve(par, objects, &prepared, symbols, &import_addresses, &thunks)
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
        (opts.force_unresolved, !opts.gnu_symbols, opts.gnu_ld, opts.mingw_symbols()),
        forced_roots,
        opts.error_limit,
        &mut warnings,
    )?;
    if !prepared.merged.is_empty() {
        let prepared = &prepared;
        symbols.definitions.for_each_value(par, |definition| definition.out = prepared.canonical(definition.out));
    }
    // Only a GNU-style link reads what planning gathered of the external
    // symbols again, to explain a relocation it cannot apply.
    if !opts.gnu_symbols {
        drop(std::mem::take(&mut prepared.externals));
    }
    phase("pe-symbols");
    let entry_definition = symbols.definitions.get(opts.image.entry.as_bytes());
    if let Some((object, symbol)) = entry_definition.and_then(|definition| definition.source()) {
        let object = &objects[object];
        let symbol = &object.symbols.at(symbol);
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
    layout::number_sections(&mut prepared)?;
    // A patch that defines an executable's missing entry would leave the entry point at its fallback: record no re-placing state, so the
    // relink is in full. A DLL's entry is optional (none under /NOENTRY); a patch that defines a missing one links in full (`missing_entry`).
    let record = candidate.as_ref().is_some_and(|candidate| {
        candidate.admit(entry_definition.is_some(), opts.image.dll, || {
            prepared.merged.is_empty()
                || bald_pe_incr_ordered_merges::ordered_renames(par, &prepared, objects, opts.gnu_ld)
        })
    });
    if let Some(path) = std::env::var_os("BALD_DUMP") {
        use std::fmt::Write as _;
        let mut out = String::new();
        let mut named = std::collections::BTreeSet::new();
        for (oi, object) in objects.iter().enumerate() {
            let mut rows = std::collections::BTreeMap::new();
            let mut at = 0;
            while at < object.symbols.len() {
                rows.insert(at, rows.len());
                at += 1 + usize::from(object.symbols.at(at).aux_count);
            }
            _ = writeln!(out, "O\t{oi}\t{}\t{}\t{}", object.sections.len(), rows.len(), object.name);
            let placements = &prepared.placements[oi];
            let local_rvas = symbols.local_rvas.object(oi, object, placements).unwrap();
            let context = bald_pe_resolve_target::RelocTargetContext {
                objects,
                local_rvas,
                placements,
                ..symbols.name_context(&prepared, &import_addresses)
            };
            // The rows of the tables that `resolve_name` reads for the names of this object, and for those that they lead to.
            for (index, symbol) in object.symbols.iter().enumerate() {
                if !matches!(symbol.storage_class, 2 | 105) {
                    continue;
                }
                let name = object.symbol_name(&symbol);
                if symbol.storage_class == 105 && symbol.section_number == -1 {
                    _ = writeln!(out, "X\tweak number {}", String::from_utf8_lossy(name));
                }
                let by_id = symbols.definitions.id_table().and_then(|table| object.name_ids(table)?.get(index).copied());
                if let Some(id) = by_id.filter(|&id| id != u32::MAX) {
                    let one = symbols.definitions.get_at(Some(id as usize), || name).map(|d| (d.rva, d.out.index()));
                    let other = symbols.definitions.get(name).map(|d| (d.rva, d.out.index()));
                    if one.is_some() && one != other {
                        _ = writeln!(out, "X\tid of {}", String::from_utf8_lossy(name));
                    }
                }
                let mut next = vec![name];
                while let Some(name) = next.pop() {
                    if !named.insert(name) {
                        continue;
                    }
                    let text = |name: &[u8]| String::from_utf8_lossy(name).into_owned();
                    let number = |n: Option<u64>| n.map_or("-".into(), |n: u64| n.to_string());
                    let bare = name.strip_prefix(b"__imp_");
                    let weak = context.coff_weak.get(name);
                    let alternate = context.alternate_names.get(name);
                    _ = writeln!(
                        out,
                        "N\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                        text(name),
                        number(context.definitions.get(name).map(|d| d.rva)),
                        number(context.absolutes.get(name).copied()),
                        u8::from(context.unresolved.contains(name)),
                        number(bare.and_then(|bare| context.import_slot_rvas.get(bare).copied())),
                        number(context.thunk_rvas.get(name).copied()),
                        weak.map_or("-".into(), |name| text(name)),
                        alternate.map_or("-".into(), |name| text(name)),
                    );
                    next.extend(weak.copied());
                    next.extend(alternate.copied());
                }
            }
            let mut seen = std::collections::BTreeSet::new();
            for si in 0..object.sections.len() {
                let Some(place) = placements.get(si) else { continue };
                if place.dropped() {
                    continue;
                }
                _ = writeln!(out, "S\t{oi}\t{si}\t{}", prepared.outsecs[place.out.index()].rva + place.off);
                if place.folded {
                    continue;
                }
                for reloc in object.relocs(si) {
                    if !seen.insert(reloc.symbol.get()) {
                        continue;
                    }
                    let symbol = object.symbols.at(reloc.symbol.index());
                    let name = String::from_utf8_lossy(object.symbol_name(&symbol)).into_owned();
                    if matches!(symbol.storage_class, 2 | 105)
                        && let Some((rva, _)) = local_rvas.in_image(reloc.symbol.index(), &symbol, placements)
                    {
                        _ = writeln!(out, "Y\t{rva}\t{name}");
                    }
                    let target = bald_pe_resolve_target::resolve_target(
                        object,
                        &symbol,
                        reloc.symbol,
                        &context,
                        bald_pe_resolve_target::DiscardedLocal::Forbid,
                    );
                    if let Ok(target) = target {
                        _ = writeln!(
                            out,
                            "T\t{oi}\t{}\t{}\t{}\t{name}",
                            rows[&reloc.symbol.index()],
                            u8::from(target.absolute()),
                            target.rva
                        );
                    }
                }
            }
        }
        for (name, rva) in &import_addresses.slots {
            _ = writeln!(out, "I\t{rva}\t{name}");
        }
        for (name, rva) in &import_addresses.thunks {
            _ = writeln!(out, "J\t{rva}\t{name}");
        }
        std::fs::write(path, out).unwrap();
    }
    let distinct = move |inputs| {
        let candidate = candidate.as_ref()?;
        bald_pe_write_record::members::distinct(inputs, objects, &candidate.shared)
    };
    let interiors = record.then(|| bald_pe_incr_refs::InteriorTargets::new(objects.len()));
    let data_crcs = (prepared.debug_plan.as_ref().is_some_and(|debug| debug.has_pdb()))
        .then(|| bald_pe_data_crcs::DataCrcs::new(par, objects));
    let relocation_options = bald_pe_incr_refs::RelocationOptions {
        machine: opts.image.machine,
        mingw: opts.mingw_symbols(),
        gnu: opts.gnu_ld,
        fixed: opts.image.fixed,
        image_base: opts.image.base,
        data_crcs: data_crcs.as_ref(),
        interiors: interiors.as_ref(),
    };
    // The image's contents, but for what its relocations' sites decide.
    let mut fill = |par: &bald_par::Par| -> Result<_> {
        let mut file = image::build(par, &prepared, &image_layout, symbol_room, image_target)?;
        script::write(&mut file, objects, &prepared, opts, &symbols, image_layout.headers_size)?;
        bald_pe_directory_merge::zero_storage(par, &mut file, objects, &prepared)?;
        bald_pe_write_zero_fill::zero_code_storage(par, &mut file, objects, &prepared)?;
        phase("pe-image-copy");
        let relocated = relocations::apply(
            par,
            &mut file,
            objects,
            relocation_options,
            &pseudo_relocs,
            &prepared,
            &symbols,
            &import_addresses,
        )
        .map_err(|error| {
            if !opts.gnu_symbols {
                return error;
            }
            bald_pe_unresolved::explain(
                par,
                objects,
                &prepared,
                (&symbols, &import_addresses),
                (opts.mingw_symbols(), opts.error_limit),
                error,
            )
        })?;
        Ok((file, relocated))
    };
    // The PDB's modules need the image's addresses, not its contents, and
    // take one thread longest to write to the file: made beside the image,
    // they are written while it and the rest of the PDB are made. A late
    // table before the image's debug sections would move those.
    let writes_early = prepared_types.is_some()
        && !scripted_reloc
        && opts.script_sections.is_none()
        && !opts.image.fixed
        && image_layout.explicit_reloc.is_none()
        && bald_pe_image_pdb::drafts_modules(objects, opts)
        && layout::debug_tail(par, &prepared, objects).is_none()
        && bald_pe_image_pdb::modules::has_relocation_site(par, objects, &prepared);
    let early = pdb_writer.as_ref().map(|writers| writers.early).filter(|_| writes_early);
    let (filled, prepared_types, modules) = match (early, prepared_types) {
        (Some(early), Some(types)) => {
            let collect = |par: &bald_par::Par| -> Result<_> {
                let types = types.wait()?;
                let addresses = (&symbols, &import_addresses);
                let sections = bald_pe_image_pdb::modules::with_relocation_table(&prepared);
                let modules = bald_pe_image_pdb::modules::collect(
                    par,
                    objects,
                    opts,
                    (&prepared, &sections),
                    addresses,
                    Some(early),
                    Some(&types),
                    |_| {},
                )?;
                Ok((types, modules))
            };
            let (filled, collected) = par.join(fill, collect);
            let filled = filled?;
            let (types, modules) = collected?;
            (filled, Some(PendingTypes::Merged(Ok(types))), Some(modules))
        }
        (_, types) => (fill(par)?, types, None),
    };
    let (mut file, mut relocated) = filled;
    let mut base_relocations = std::mem::take(&mut relocated.base_relocations);
    phase("pe-image-relocate");
    let i386 = opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let i386_base = i386.then_some(opts.image.base);
    base_relocations.extend(image::write_imports(&mut file, &prepared, &import_addresses, i386_base)?);
    if let Some(image) = &arm64ec {
        base_relocations.extend(image.write_imports(&mut file, &prepared, &symbols, opts.image.base)?);
    }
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
    let import_directories = match arm64ec.as_ref().and_then(|image| image.iat_directory(&prepared)) {
        Some([rva, size]) => [import_directories[0], import_directories[1], rva, size],
        None => import_directories,
    };
    let load_config = if opts.gnu_ld { [0, 0] } else { security::load_config(&file, objects, &prepared, &symbols)? };
    let export_directory = metadata::write_exports(
        &mut file,
        &prepared,
        (&symbols, &import_addresses),
        opts.image.base,
        opts.gnu_ld.then_some(opts.timestamp),
        (opts.replan.as_deref(), &arm64ec.as_ref().map(|image| image.export_rvas(&prepared)).unwrap_or_default()),
        opts.error_limit,
    )?;
    let base_file = opts.base_file.then(|| {
        let mut rvas: Vec<u64> = base_relocations.iter().map(|&(rva, _)| rva).collect();
        rvas.sort_unstable();
        rvas
    });
    bald_pe_fast_reloc::finish_absolute_sections(
        &mut file,
        &relocated.absolute_sections,
        reloc_layout.directory[1] != 0,
    );
    // The SECTION sentinel counts the image's sections, which a patch that adds `.reloc` or an output section would change even in objects it
    // leaves alone: an image with any relinks in full.
    let sentinels = !relocated.absolute_sections.is_empty();
    let exception_directory = match &arm64ec {
        Some(image) => image.write(&mut file, objects, &prepared)?,
        None => metadata::exception_directory(
            par,
            &mut file,
            objects,
            &prepared,
            opts.mingw_symbols(),
            opts.replan.as_deref(),
        )?,
    };
    section_overrides.apply_permissions(&mut prepared.outsecs);
    let (tls_directory, tls_alignments) = metadata::tls(par, &mut file, objects, &prepared, &symbols, i386, record)?;
    let entry_definition = symbols.definitions.get(opts.image.entry.as_bytes());
    // An ARM64EC entry point's export thunk is the loader's x64 entry.
    let entry_rva = match (arm64ec.as_ref().and_then(|image| image.entry_rva(&prepared)))
        .or_else(|| entry_definition.map(|definition| definition.rva))
        .or_else(|| relocations::entry_rva(&opts.image.entry, opts.image.base, &prepared, &symbols, &import_addresses))
    {
        Some(rva) => rva,
        None if opts.image.dll && opts.gnu_dll_only => {
            bald_pe_image_entry::fallback_entry(&prepared, opts, &mut warnings)?
        }
        None if opts.image.dll && !opts.require_entry => bald_pe_image_entry::dll_entry(opts, &mut warnings),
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
            options: bald_pe_write_headers::HeaderOptions {
                section_alignment: u32::try_from(prepared.sect_align)
                    .map_err(|e| bald_error::implementation::integer_context(e, "PE section alignment exceeds u32"))?,
                ..bald_pe_write_headers::header_options(opts, opts.no_seh || security.no_seh(load_config[0] != 0))
            },
            dos_stub: opts.dos_stub.as_deref(),
            output_sections: &prepared.outsecs,
            section_order: &prepared.order,
            statement_only: &if prepared.gnu_ld { prepared.statement_only() } else { Vec::new() },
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
    if let Some(path) = std::env::var_os("BALD_DUMP") {
        use std::io::Write as _;
        let mut out = std::fs::OpenOptions::new().append(true).open(path).unwrap();
        for (rva, kind) in &base_relocations {
            writeln!(out, "B\t{rva}\t{kind}").unwrap();
        }
        let head: Vec<String> =
            file[..image_layout.headers_size as usize].iter().map(|byte| byte.to_string()).collect();
        writeln!(out, "H\t{}", head.join("\t")).unwrap();
    }
    bald_pe_coff_symtab::append(
        par,
        &mut file,
        &bald_pe_coff_symtab::Inputs {
            objects,
            placements: &prepared.placements,
            outsecs: &prepared.outsecs,
            order: &prepared.order,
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
                let archives = bald_pe_write_record::archives(opts);
                #[expect(clippy::disallowed_methods, reason = "a root: the inputs are recorded on a thread of its own")]
                let inputs = bald_par::Par::enter(|par| {
                    bald_pe_write_record::record_inputs(
                        par,
                        archives,
                        (objects, imports, opts),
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
            let pdb = bald_pe_image_pdb::pdb(
                par,
                objects,
                opts,
                &prepared,
                &symbols,
                (&import_addresses, imports),
                &file,
                &mut phase,
                pdb_writer,
                prepared_types,
                modules,
                data_crcs.as_ref(),
            );
            phase("pe-pdb");
            pdb
        };
        let pdb = if let Some(writer) = image_writer {
            alongside_image(par, |par| writer(par, ImagePart::Whole(&file)), build_pdb)?
        } else {
            build_pdb()?
        };
        if image_writer.is_some() {
            phase("pe-image-write-wait");
        }
        let recorded = recorded.map(|handle| handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        Ok((pdb, recorded))
    })?;
    if let Some((identity, debug)) = pdb.identity.zip(prepared.debug_plan.as_ref()) {
        let at = prepared.outsecs[debug.out.index()].file_off + debug.record_off + 4;
        file.get_mut(at as usize..at as usize + identity.len())
            .context("the PE CodeView record is outside the image")?
            .copy_from_slice(&identity);
        if let Some(writer) = image_writer {
            writer(par, ImagePart::At(at, &identity))?;
        }
    }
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
            let mut tables = tables;
            if let Some(tables) = &mut tables {
                tables.free_streams();
            }
            // The link let go of more than this job needs.
            bald_bumpalloc::release_idle();
            let states = tables.as_ref().map_or_else(Vec::new, |tables| tables.states(par));
            // Sent before this job runs, or by none.
            let inputs = bald_pe_write_record::record_inputs(
                par,
                bald_pe_write_record::archives(opts),
                (objects, imports, opts),
                (&prepared, &symbols, &import_addresses),
                (&interiors, &tls_alignments, &security, sentinels),
                file,
            );
            let pdb = (&patches[..], &states[..], &crcs[..]);
            let (incremental, state) = bald_pe_write_record::snapshot(
                par,
                distinct(inputs),
                (objects, imports, opts),
                (&prepared, &symbols, &import_addresses),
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
            recorded.and_then(distinct),
            (objects, imports, opts),
            (&prepared, &symbols, &import_addresses),
            (&file, protected, pseudo_state),
            (&patches, &states, &crcs),
        );
        let state = state.map(|bytes| RecordedState { bytes, uses: tables.as_ref().map(|tables| tables.uses(par)) });
        // Tens of thousands of small tables: the process's end frees them sooner.
        let _planned = bald_process_lifetime::LinkLifetime::new(prepared, !bald_execution::embedded());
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

/// A distinct name identifies a replaceable input. Repeated member
/// names from the same archive can only be kept with that archive fixed.
struct RecordCandidate {
    shared: Vec<usize>,
}
impl RecordCandidate {
    fn check<'a>(loader: bool, names: impl Iterator<Item = (&'a str, u32)>) -> Option<Self> {
        if loader {
            return None;
        }
        let mut seen = rustc_hash::FxHashMap::default();
        let mut shared = Vec::new();
        for (index, (name, archive)) in names.enumerate() {
            if let Some((other, first)) = seen.insert(name, (index, archive)) {
                if archive == 0 || first != archive {
                    return None;
                }
                shared.extend([other, index]);
            }
        }
        Some(Self { shared })
    }
    fn admit(&self, entry: bool, dll: bool, ordered_merges: impl FnOnce() -> bool) -> bool {
        (entry || dll) && ordered_merges()
    }
}

#[test]
fn recording_waits_for_the_loader_names_merges_and_entry() {
    assert!(RecordCandidate::check(true, [("main", 0)].into_iter()).is_none());
    assert!(RecordCandidate::check(false, [("dup", 0), ("dup", 0)].into_iter()).is_none());
    let names = |x, y| RecordCandidate::check(false, [("a(b)", x), ("a(b)", y)].into_iter());
    assert!(names(0, 1).is_none());
    assert!(names(1, 0).is_none());
    assert!(names(1, 2).is_none());
    assert_eq!(names(1, 1).unwrap().shared, [0, 1]);
    let candidate = || RecordCandidate::check(false, [("a", 0), ("b", 0)].into_iter()).unwrap();
    assert!(!candidate().admit(false, false, || panic!("veto already known")));
    assert!(!candidate().admit(true, false, || false));
    assert!(candidate().admit(false, true, || true));
}

/// lld-link points a `__buildid` the link knows, weak or defined, at the
/// CodeView record's GUID (compiler-rt's profile runtime reads it).
fn define_build_id<'a>(symbols: &mut symbols::Symbols<'a>, prepared: &bald_pe_write_prepare::Prepared<'a>) {
    let Some(debug) = prepared.debug_plan.as_ref().filter(|debug| debug.record_size != 0) else {
        return;
    };
    let name: &'static [u8] = if prepared.i386 { b"___buildid" } else { b"__buildid" };
    let known = |name| {
        symbols.definitions.contains_key(name)
            || symbols.absolutes.contains_key(name)
            || prepared.symbols.coff_weak_by_source.contains_key(name)
            || prepared.symbols.alternate_by_source.contains_key(name)
    };
    if known(name) {
        symbols.absolutes.remove(name);
        // The object that defines it (the profile runtime does) reads the
        // GUID too, not its own zeros.
        if let Some((object, index)) = symbols.definitions.get(name).and_then(|own| own.source()) {
            symbols.local_rvas.clear(object, index);
        }
        let rva = prepared.outsecs[debug.out.index()].rva + debug.record_off + 4;
        symbols.replace_definition(name, bald_pe_write_plan::Def::synthetic(rva, debug.out));
    }
}
