use bald_pe_write_types::SyntheticOptions;
use bstr::BString;
pub mod synthetics;
use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_export as export;
use bald_pe_export_request::AssignedExport;
use bald_pe_import as import;
use bald_pe_placements::Placements;
use bald_pe_section_gc::gc::GcOptions;
use bald_pe_section_icf::IcfOptions;
use bald_pe_section_plan::attributes::Overrides;
use bald_pe_write_plan::{DebugPlan, OutSec, PeOptions, TraditionalImportPlan};
use bald_pe_write_sections::plan_with_security_timed as plan_sections;
use bald_pe_write_symbols::{imports, symbols};
use bald_pe_write_types::{OutputSectionId, RelocationSite};
use bald_pe_write_validate::{ValidationOptions, validate_options};
use rustc_hash::{FxHashMap, FxHashSet};
#[derive(Clone, Copy)]
pub struct MergedSection {
    pub target: OutputSectionId,
    pub offset: u64,
}
pub struct Prepared<'a> {
    /// The name table the objects' name IDs refer to, if any.
    pub names: bald_coff::Names<'a>,
    pub script_outputs: Vec<Option<OutputSectionId>>,
    pub deferred_merges: Vec<(&'a [u8], &'a [u8])>,
    pub merged: Vec<Option<MergedSection>>,
    pub original_sizes: Vec<u64>,
    /// `.tls`, when a merge put it behind another section's contents.
    pub merged_tls: Option<OutputSectionId>,
    pub warnings: Vec<bald_pe_warning::Warning>,
    pub runtime_pseudo_reloc: Option<(OutputSectionId, u64, u64)>,
    pub comdats: Vec<Vec<Option<bald_pe_comdat::Comdat>>>,
    pub gnu_ld: bool,
    pub spelling: bald_pe_names::Spelling,
    pub file_align: u64,
    pub sect_align: u64,
    pub arm64: bool,
    /// An ARM64EC image: x64 and ARM64 code (`bald_pe_arm64ec`).
    pub arm64ec: bool,
    pub i386: bool,
    /// The image carries no base relocations (`--disable-reloc-section`).
    pub fixed: bool,
    pub thunk_size: u64,
    pub thunk_offsets: Vec<u64>,
    pub outsecs: Vec<OutSec>,
    pub out_index: FxHashMap<&'a [u8], OutputSectionId>,
    pub placements: Vec<Placements>,
    pub externals: bald_pe_externals::Externals<'a>,
    pub traditional_import: Option<TraditionalImportPlan>,
    pub directive_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub alternate_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub weak_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub blocked_anti_aliases: Vec<(&'a [u8], &'a [u8])>,
    pub local_weak: Vec<bald_pe_weak::Alias<'a>>,
    pub coff_weak_by_source: FxHashMap<&'a [u8], &'a [u8]>,
    pub ctor_list_out: Option<OutputSectionId>,
    pub dtor_list_out: Option<OutputSectionId>,
    pub common_place: FxHashMap<&'a [u8], u64>,
    pub common_out: Option<OutputSectionId>,
    /// Each common symbol's (offset, size) in `common_out`.
    pub common_spans: Vec<(u64, u64)>,
    /// The same symbols, for a script to place.
    pub script_commons: Vec<symbols::ScriptCommon<'a>>,
    pub forced_symbols: Vec<&'a [u8]>,
    pub forced_imports: FxHashSet<&'a [u8]>,
    pub thunk_syms: Vec<BString>,
    pub idata_plan: import::Idata,
    pub delay_plan: bald_pe_delay_import::Plan,
    pub delay_layout: Option<DelayLayout>,
    pub idata_section: Option<IdataSection>,
    pub export_requests: Vec<AssignedExport>,
    /// An ARM64EC image's function exports' thunks' `EXP+` names, in the
    /// order the link met them (their thunks' order); empty elsewhere.
    pub export_order: Vec<BString>,
    /// lld-link's: the export requests merging ignored whose other targets must resolve too (`bald_pe_write_exports::ExportPlan::dropped`).
    pub dropped_exports: Vec<(BString, BString)>,
    pub edata_plan: Option<export::Edata>,
    pub thunk_base: u64,
    pub text_idx: Option<OutputSectionId>,
    pub edata_offset: u64,
    pub script_reloc: Option<(OutputSectionId, u64, u64)>,
    pub edata_idx: Option<OutputSectionId>,
    pub debug_plan: Option<DebugPlan>,
    pub arm64_range_thunks: FxHashMap<RelocationSite, bald_pe_write_types::RangeThunk>,
    /// `Islands::crowded`.
    pub crowded_islands: bool,
    pub order: Vec<OutputSectionId>,
    /// Per output section, the empty tail an incremental link leaves for a re-placing patch: (offset in the section, length). Empty elsewhere.
    pub reserves: Vec<(u64, u64)>,
}
impl Prepared<'_> {
    /// In a GNU ld link, the outputs SizeOfInitializedData leaves out: bfd counts
    /// SEC_DATA, which an input section or a table the linker builds gives
    /// an output, and script data statements (`LONG`) alone do not, except
    /// in `.idata`, which GNU ld 2.44 counts even holding only its terminator,
    /// and the `.reloc` it builds.
    pub fn statement_only(&self) -> Vec<bool> {
        let counted = |out: &OutSec| matches!(out.name.as_slice(), b".idata" | b".reloc");
        let mut only: Vec<bool> = self.outsecs.iter().map(|out| !counted(out)).collect();
        let fed = self.placements.iter().flatten().filter(|p| !p.dropped()).map(|p| p.out);
        let tables = [self.edata_idx, self.debug_plan.as_ref().map(|d| d.out), self.common_out, self.text_idx];
        let imports = [self.idata_section.map(IdataSection::id)]
            .into_iter()
            .chain([self.traditional_import.filter(|i| i.iat_size != 0).map(|i| i.out)]);
        let built = [self.runtime_pseudo_reloc.filter(|t| t.2 != 0).map(|t| t.0), self.script_reloc.map(|t| t.0)]
            .into_iter()
            .chain(self.delay_layout.iter().flat_map(|d| [Some(d.data), Some(d.writable)]));
        let commons = self.script_commons.iter().filter_map(|common| Some(common.elsewhere?.0));
        for out in fed.chain(commons).chain(tables.into_iter().chain(imports).chain(built).flatten()) {
            if let Some(slot) = only.get_mut(self.canonical(out).index()) {
                *slot = false;
            }
        }
        only
    }
    /// Whether an external definition of `name` lost its section to
    /// /OPT:REF: it still settled the name when symbols resolved. Scans every
    /// symbol, so only rare diagnostics ask.
    pub fn collected_definition(&self, objects: &[CoffObject<'_>], name: &[u8]) -> bool {
        objects.iter().zip(&self.placements).any(|(object, placements)| {
            object.symbols.iter().any(|symbol| {
                symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                    && symbol.section_number > 0
                    && placements.get(symbol.section_number as usize - 1).is_some_and(|p| p.collected())
                    && object.symbol_name(&symbol) == name
            })
        })
    }

    pub fn native_candidate(&self, opts: &bald_pe_write_plan::PeOptions, objects: &[CoffObject<'_>]) -> bool {
        let has_call_graph = || {
            !opts.call_graph_order.is_empty()
                || !opts.call_graph_order_file
                    && objects
                        .iter()
                        .any(|o| (0..o.sections.len()).any(|si| o.section_name_at(si) == b".llvm.call-graph-profile"))
        };
        opts.incremental
        && opts.script_sections.is_none()
        && opts.section_starts.is_empty()
        && opts.incremental_record
        // Private ABS and section defaults publish an exact owner/election forest. The recorder still requires that forest before saving state.
        && self.local_weak.iter().all(|a| {
            let section = objects[a.object].symbols.at(a.target.index()).section_number;
            section == bald_coff_types::IMAGE_SYM_ABSOLUTE || section > 0
        })
        && !opts.icf.enabled()
        && !opts.image.fixed
        && !self.crowded_islands
        // Patches assume first-copy ANY selection. An unchanged link can
        // still use the input and output proofs without a patch record.
        && !self.autortfm_comdats(opts.image.machine, objects)
        && (opts.no_call_graph_profile_sort || !has_call_graph())
    }
    fn autortfm_comdats(&self, machine: u16, objects: &[CoffObject<'_>]) -> bool {
        machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64
            && (self.comdats.iter().flatten().any(|role| {
                matches!(
                    role,
                    Some(bald_pe_comdat::Comdat::Leader { selection: bald_pe_comdat::LeaderMode::AUTO_RTFM_ANY, .. })
                )
            }) || objects
                .iter()
                .any(|object| !object.selected_comdats.is_empty() && bald_pe_comdat::has_autortfm_prefix(object)))
    }
    pub fn thunk_offset(&self, index: usize) -> Option<u64> {
        self.thunk_offsets.get(index).copied().or_else(|| (index as u64).checked_mul(self.thunk_size))
    }
    pub fn original_size(&self, out: OutputSectionId) -> u64 {
        self.original_sizes.get(out.index()).copied().unwrap_or(self.outsecs[out.index()].size)
    }
    /// LLD's original textSec survives a rename. An actual merge into an
    /// existing output leaves an empty textSec, so its header fields stay zero.
    pub fn header_text_section(&self) -> Option<OutputSectionId> {
        let alias = *self.out_index.get(b".text".as_slice())?;
        if self.outsecs[alias.index()].name == b".text" {
            return Some(alias);
        }
        self.outsecs
            .iter()
            .position(|section| section.name == b".text")
            .map(OutputSectionId::from_usize_unchecked)
            .or(Some(alias))
    }
    pub fn canonical(&self, out: OutputSectionId) -> OutputSectionId {
        self.merged.get(out.index()).copied().flatten().map_or(out, |merged| merged.target)
    }
}
#[derive(Clone, Copy)]
pub struct DelayLayout {
    pub data: OutputSectionId,
    pub writable: OutputSectionId,
    pub writable_off: u64,
    pub text: OutputSectionId,
    pub text_off: u64,
    pub pdata: OutputSectionId,
    pub pdata_off: u64,
    pub xdata: OutputSectionId,
    pub xdata_off: u64,
}
#[derive(Clone, Copy)]
pub enum IdataSection {
    Short(OutputSectionId),
    Mixed(OutputSectionId),
}
impl IdataSection {
    pub fn id(self) -> OutputSectionId {
        match self {
            Self::Short(index) | Self::Mixed(index) => index,
        }
    }
}
pub fn prepare_timed<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (source_imports, names): (&[ShortImport], bald_coff::Names<'a>),
    opts: &'a PeOptions,
    export_options: bald_pe_write_exports::ExportOptions<'_>,
    attributes: &Overrides<'a>,
    phase: &mut dyn FnMut(&str),
) -> Result<Prepared<'a>> {
    if !opts.gnu_ld {
        bald_coff_distinct_directives::validate_fail_if_mismatch(par, objects)?;
    }
    let image = &opts.image;
    let validation = ValidationOptions {
        machine: image.machine,
        file_alignment: image.file_alignment,
        section_alignment: image.section_alignment,
        stack_reserve: image.stack_reserve,
        stack_commit: image.stack_commit,
        heap_reserve: image.heap_reserve,
        heap_commit: image.heap_commit,
    };
    let (file_align, sect_align, arm64, mut thunk_size) = validate_options(objects, source_imports, validation)?;
    let thunk_alignment = if !opts.gnu_ld && image.machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64 {
        16
    } else if arm64 {
        4
    } else {
        1
    };
    thunk_size = bald_arithmetic::align_up_pow2(thunk_size + u64::from(opts.function_pad_min), thunk_alignment);
    let i386 = image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    // GC and safe ICF must see the same COFF targets as the export table, including decorated names that resolve through weak/alternate aliases.
    let mut export_requests =
        bald_pe_write_exports::collect(objects, source_imports, export_options, export_options.filter.i386)?;
    if image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC {
        bald_pe_arm64ec_imports::exports::fix_up(objects, &mut export_requests);
    }
    let export_order = if image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC {
        bald_pe_arm64ec_imports::exports::thunk_order(&export_requests)
    } else {
        Vec::new()
    };
    // lld-link takes an i386 `/ORDER` file's undecorated names as C names.
    let mingw = opts.stdcall.mingw;
    let order: Vec<bstr::BString> = (opts.order.iter())
        .map(|name| match bald_pe_write_types::lld_decorated(name.as_slice(), mingw) {
            false if i386 => bstr::BString::from([b"_".as_slice(), name.as_slice()].concat()),
            _ => name.clone(),
        })
        .collect();
    let call_graph = bald_pe_section_plan::CallGraphOptions {
        enabled: !opts.no_call_graph_profile_sort,
        named: &opts.call_graph_order,
        named_file: opts.call_graph_order_file,
        order: &order,
        print_symbol_order: opts.print_symbol_order.as_deref(),
    };
    let discovery = bald_pe_section_discovery::DiscoveryOptions {
        msvc_ltcg: opts.msvc_ltcg,
        gnu_ld: opts.gnu_ld,
        guard_cf: opts.guard_cf,
        lld_link: opts.stdcall.msvc,
        mingw: opts.mingw_symbols(),
        mingw_names: opts.mingw_section_names,
        force_multiple: opts.force_multiple || opts.allow_multiple_definition,
        warn_multiple: opts.force_multiple,
        arm64ec: image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC,
        verbose: opts.verbose,
    };
    let script_sections = opts.script_sections.as_ref();
    let entry = image.entry.as_str();
    let slotted = opts.slotted_inputs();
    let roots = symbols::export_roots(&export_requests, entry);
    let mut sections = plan_sections(
        par,
        objects,
        opts.gc_sections.then_some(GcOptions {
            script_sections,
            command_absolute_values: &opts.command_absolute_values,
            gnu_ld: opts.gnu_ld,
            i386,
            msvc_weak: opts.msvc_weak,
            prefer_nonzero_weak: opts.prefer_nonzero_weak(),
            retain_mingw_personalities: !opts.gnu_ld && discovery.mingw,
            entry,
            exports: &export_requests,
            export_all: export_options.all_symbols,
            filter: export_options.filter,
            imports: source_imports,
            names,
            arm64ec: image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC,
        }),
        IcfOptions {
            command_absolute_values: &opts.command_absolute_values,
            reuse: opts.replan.as_deref(),
            mode: opts.icf,
            exports: &export_requests,
            export_all: export_options.all_symbols,
            imports: source_imports,
            filter: export_options.filter,
        },
        discovery,
        slotted,
        (call_graph, entry, attributes, names),
        phase,
    )?;
    if let Some(script) = script_sections {
        bald_pe_script_plan::apply(par, objects, script, &mut sections, sect_align, image.base)?;
        // It may have dropped sections.
        sections.externals = Default::default();
    }
    phase("pe-section-layout");
    let mut symbols = symbols::plan(par, objects, opts, &mut sections, source_imports, names)?;
    if let Some(warn) = opts.duplicate_weak {
        sections.warnings.extend(symbols::check_duplicate_weak(
            par,
            objects,
            &symbols,
            &sections.placements,
            warn,
            opts.msvc_weak,
        )?);
    }
    symbols::constant_import_aliases(source_imports, &symbols.defined, &mut symbols.alternate_by_source);
    if image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC {
        bald_pe_arm64ec_imports::drop_shadowed_aliases(
            source_imports.iter().map(|import| (import.name.as_slice(), import.import_type)),
            &mut symbols.coff_weak_by_source,
            &mut symbols.weak_aliases,
        );
        for (plain, mangled) in bald_pe_arm64ec_imports::exports::aliases(objects, &export_requests) {
            if !symbols.defined.contains_key(plain) && !symbols.coff_weak_by_source.contains_key(plain) {
                symbols.alternate_by_source.entry(plain).or_insert(mangled);
            }
        }
    }
    phase("pe-symbol-plan");
    let mut imports = imports::plan(
        par,
        objects,
        (
            source_imports,
            (&opts.delay_load, opts.delay_unload),
            image.machine,
            opts.safe_seh,
            opts.guard_cf,
            (!discovery.force_multiple).then_some(opts.gnu_ld || !opts.gc_sections),
            opts.gc_sections,
            (opts.gnu_ld, opts.gnu_default_layout()),
        ),
        &mut sections,
        &symbols.defined,
        &symbols.alternate_by_source,
        &symbols.coff_weak_by_source,
        &roots,
    )?;
    if image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC
        && imports.idata.size != 0
        && imports.mixed_out.is_none()
    {
        imports.idata.detach_iat();
        reserve_ec_iat(&mut sections, imports.idata.iat_size);
    }
    phase("pe-import-plan");
    let input_edata = sections.has_input_exports(objects);
    let exports = bald_pe_write_exports::plan(
        par,
        (objects, &sections.placements),
        &symbols.common_place,
        export_options,
        export_options.filter.i386,
        export_requests,
        input_edata,
    )?;
    // /FORCE:UNRESOLVED: names nothing defines, imports or aliases may become absolute zero, which an ARM64 branch reaches through a thunk.
    let force_unresolved = opts.force_unresolved && arm64;
    let thunk_names: FxHashSet<&[u8]> =
        if force_unresolved { imports.thunk_syms.iter().map(|s| s.as_slice()).collect() } else { FxHashSet::default() };
    let unresolved = |name: &[u8]| {
        let mut name = name;
        for _ in 0..=symbols.coff_weak_by_source.len() + symbols.alternate_by_source.len() {
            if symbols.defined.contains_key(name) {
                return false;
            }
            if symbols.absolute_names.contains(name) {
                return true;
            }
            let Some(&next) = symbols.coff_weak_by_source.get(name).or_else(|| symbols.alternate_by_source.get(name))
            else {
                break;
            };
            name = next;
        }
        force_unresolved
            && !(symbols.defined.contains_key(name)
                || symbols.alternate_by_source.contains_key(name)
                || symbols.coff_weak_by_source.contains_key(name)
                || symbols.common_place.contains_key(name)
                || thunk_names.contains(name))
    };
    let synthetics = synthetics::plan(
        par,
        objects,
        source_imports,
        SyntheticOptions {
            ex_dll_characteristics: opts.ex_dll_characteristics.encoded(opts.cet_compat),
            build_id: opts.build_id,
            guid_of_pdb: opts.guid_of_pdb(),
            incremental: opts.incremental,
            gnu_debug_directory: opts.gnu_debug_directory,
            debug_record: opts.debug_record,
            separate_debug_directory: opts.separate_debug_directory,
            guard_cf: opts.guard_cf,
            function_pad_min: opts.function_pad_min,
            timestamp: if opts.gnu_ld { 0 } else { opts.timestamp },
            machine: image.machine,
            section_alignment: image.section_alignment,
            pdb_path: opts.pdb_path.as_deref(),
            repro: opts.repro,
            force_unresolved: opts.force_unresolved,
            section_layout: &opts.section_layout,
            slotted,
        },
        (thunk_size, opts.gnu_ld),
        &mut sections,
        (&imports, &exports, entry),
        (force_unresolved || arm64 && !symbols.absolute_names.is_empty())
            .then_some(&unresolved as &dyn Fn(&[u8]) -> bool),
    )?;
    sections.warnings.extend(exports.warnings);
    if let Some(out) = symbols.common_out {
        let offsets = symbols.common_place.values_mut();
        for off in offsets.chain(symbols.common_spans.iter_mut().map(|(off, _)| off)) {
            *off += synthetics.islands.moved(out, *off);
            synthetics.moved_zeros.follow(out, off);
        }
    }
    Ok(Prepared {
        names,
        script_outputs: sections.script_outputs,
        deferred_merges: sections.deferred_merges,
        merged: Vec::new(),
        original_sizes: Vec::new(),
        merged_tls: None,
        warnings: sections.warnings,
        runtime_pseudo_reloc: None,
        comdats: sections.comdats,
        gnu_ld: opts.gnu_ld,
        spelling: bald_pe_names::Spelling { i386, gnu: opts.gnu_ld, demangle: !opts.no_map_demangle },
        file_align,
        sect_align,
        arm64,
        arm64ec: image.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC,
        i386,
        fixed: image.fixed,
        thunk_size,
        thunk_offsets: synthetics.thunk_offsets,
        outsecs: sections.outsecs,
        out_index: sections.out_index,
        externals: sections.externals,
        placements: sections.placements,
        traditional_import: sections.traditional_import,
        directive_aliases: symbols.directive_aliases,
        alternate_by_source: symbols.alternate_by_source,
        weak_aliases: symbols.weak_aliases,
        blocked_anti_aliases: symbols.blocked_anti_aliases,
        local_weak: symbols.local_weak,
        coff_weak_by_source: symbols.coff_weak_by_source,
        ctor_list_out: symbols.ctor_list_out,
        dtor_list_out: symbols.dtor_list_out,
        common_place: symbols.common_place,
        common_out: symbols.common_out,
        common_spans: symbols.common_spans,
        script_commons: symbols.script_commons,
        forced_symbols: imports.forced_symbols,
        forced_imports: imports.forced_imports,
        thunk_syms: imports.thunk_syms,
        idata_plan: imports.idata,
        delay_plan: imports.delay,
        delay_layout: synthetics.delay_layout,
        idata_section: synthetics.idata_section,
        export_requests: exports.requests,
        export_order,
        dropped_exports: exports.dropped,
        edata_plan: exports.edata,
        thunk_base: synthetics.thunk_base,
        text_idx: synthetics.text_idx,
        edata_idx: synthetics.edata_idx,
        edata_offset: 0,
        script_reloc: None,
        debug_plan: synthetics.debug_plan,
        arm64_range_thunks: synthetics.arm64_range_thunks,
        crowded_islands: synthetics.islands.crowded,
        order: synthetics.order,
        reserves: Vec::new(),
    })
}
/// An ARM64EC image's import address tables, which start `.rdata`, its other
/// contents starting the next page (lld-link's `appendECImportTables`).
fn reserve_ec_iat(sections: &mut bald_pe_section_plan::SectionPlan<'_>, size: u64) {
    let page = bald_arithmetic::align_up_pow2(size, 4096);
    let Some(&rdata) = sections.out_index.get(b".rdata".as_slice()) else {
        let index = OutputSectionId::from_usize_unchecked(sections.outsecs.len());
        sections.outsecs.push(OutSec::unplaced(b".rdata", 0x4000_0040, 8, page, true));
        sections.out_index.insert(b".rdata", index);
        return;
    };
    for placement in
        sections.placements.iter_mut().flat_map(Placements::each_mut).filter(|p| !p.dropped() && p.out == rdata)
    {
        placement.off += page;
    }
    let section = &mut sections.outsecs[rdata.index()];
    section.size += page;
    section.align = section.align.max(8);
    section.has_raw = true;
    section.initialized_size = None;
}

/// Append a linker-generated table to the read-only data section before layout.
pub fn reserve_rdata(prepared: &mut Prepared<'_>, size: u64) -> Result<(OutputSectionId, u64)> {
    let index = if let Some(&index) = prepared.out_index.get(b".rdata".as_slice()) {
        index
    } else {
        let index = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
        prepared.outsecs.push(OutSec::unplaced(b".rdata", 0x40000040, 4, 0, true));
        prepared.out_index.insert(b".rdata", index);
        prepared.order.push(index);
        index
    };
    let section = &mut prepared.outsecs[index.index()];
    let offset =
        bald_arithmetic::checked_align_up(section.size, 4).context("PE read-only table alignment overflows u64")?;
    section.size = offset.checked_add(size).context("PE read-only table size overflows u64")?;
    section.align = section.align.max(4);
    section.has_raw = true;
    section.initialized_size = None;
    Ok((index, offset))
}
