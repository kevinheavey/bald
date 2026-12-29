use crate::{IdataSection, SyntheticOptions, imports::ImportPlan};
use anyhow::{Context, Result, bail};
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE,
    IMAGE_SCN_MEM_READ, IMAGE_SCN_MEM_WRITE,
};
use bald_pe_range_thunks::{ImportThunks, RangeThunks, Unresolved};
use bald_pe_section_plan::{SectionPlan, zeros};
use bald_pe_write_exports::ExportPlan;
use bald_pe_write_plan::{DebugPlan, OutSec, codeview_guid_and_digests};
use bald_pe_write_types::OutputSectionId;
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};
/// The most ARM64EC code an import brings: its thunk and its extended check
/// thunk (`bald_pe_arm64ec_import_layout`).
const ARM64EC_IMPORT_CODE: u64 = 12 + 28;

pub(super) struct SyntheticPlan<'a> {
    pub delay_layout: Option<crate::DelayLayout>,
    pub thunk_base: u64,
    pub thunk_offsets: Vec<u64>,
    pub text_idx: Option<OutputSectionId>,
    pub idata_section: Option<IdataSection>,
    pub edata_idx: Option<OutputSectionId>,
    pub debug_plan: Option<DebugPlan>,
    pub arm64_range_thunks: RangeThunks,
    pub islands: bald_pe_range_thunks::Islands<'a>,
    pub order: Vec<OutputSectionId>,
    pub moved_zeros: zeros::Moves<'a>,
}
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the synthetic sections' inputs")]
pub(super) fn plan<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'_>],
    source_imports: &[ShortImport],
    opts: SyntheticOptions<'a>,
    thunk_layout: (u64, bool),
    sections: &mut SectionPlan<'_>,
    (imports, exports, entry): (&ImportPlan<'_>, &ExportPlan, &str),
    unresolved: bald_pe_range_thunks::Unresolved<'_>,
) -> Result<SyntheticPlan<'a>> {
    let targets = if opts.guard_cf && !imports.thunk_syms.is_empty() {
        let roots: Vec<&[u8]> = exports
            .requests
            .iter()
            .filter(|r| !r.is_forwarder())
            .map(|r| r.target_name().as_slice())
            .chain([entry.as_bytes()])
            .collect();
        let externals = &sections.externals;
        let names: Vec<&[u8]> = sections.guard_names.take().unwrap_or_else(|| {
            let (placements, roles) = (&sections.placements, &sections.comdats);
            let folds = Default::default();
            bald_pe_section_placement::guard::aligned(par, objects, placements, roles, &folds, (&roots, externals)).1
        });
        let thunks = imports.thunk_syms.iter().map(|name| name.as_slice());
        bald_pe_section_placement::guard::taken(par, thunks, &names, &roots, externals)
    } else {
        FxHashSet::default()
    };
    // An ARM64EC image's thunks go among its code's ranges (`bald_pe_arm64ec`).
    let thunk_syms: &[BString] =
        if opts.machine == bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC { &[] } else { &imports.thunk_syms };
    let (mut thunk_base, mut text_idx, thunk_offsets) =
        reserve_import_thunks(sections, thunk_syms, thunk_layout, opts, &targets);
    let idata_section = add_idata_section(sections, imports, thunk_layout.1);
    let edata_idx = add_edata_section(sections, exports);
    let debug_plan = add_debug_section(par, objects, source_imports, sections, opts)?;
    let mut islands = bald_pe_range_thunks::Islands::new(opts.slotted);
    let arm64_range_thunks =
        if matches!(opts.machine, IMAGE_FILE_MACHINE_ARM64 | bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC) {
            // An ARM64EC image's import thunks are not placed yet, and will
            // move the code merged into `.text` after its own.
            let import_thunks = if opts.machine == IMAGE_FILE_MACHINE_ARM64 {
                let names = imports.thunk_syms.iter().map(|name| name.as_slice());
                ImportThunks::new(text_idx, names, &thunk_offsets, thunk_layout.0)
            } else {
                let count = imports.idata.iat_slots.len() + imports.delay.slots.len();
                ImportThunks { growth: count as u64 * ARM64EC_IMPORT_CODE, ..ImportThunks::default() }
            };
            reserve_arm64_range_thunks(
                objects,
                sections,
                &mut text_idx,
                (opts.section_alignment as u64, unresolved, &import_thunks),
                &mut thunk_base,
                &mut islands,
            )?
        } else {
            FxHashMap::default()
        };
    let mut moved_zeros = zeros::Moves::new(objects);
    let delay_layout = if imports.delay.size == 0 {
        None
    } else {
        let data = add_output_section::<true>(
            sections,
            b".didat",
            IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
            8,
            imports.delay.size,
        );
        let (writable, writable_off) = reserve::<
            { IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE },
        >(
            par, sections, &mut moved_zeros, b".data", 8, imports.delay.writable_size
        );
        let (text, text_off) = reserve::<{ IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE }>(
            par,
            sections,
            &mut moved_zeros,
            b".text",
            if opts.guard_cf {
                16
            } else if imports.delay.machine == bald_pe_delay_import::Machine::Arm64 {
                4
            } else {
                1
            },
            imports.delay.text_size,
        );
        // x86 has no table-based unwinding: its resolvers need no records.
        let ((pdata, pdata_off), (xdata, xdata_off)) = if imports.delay.machine == bald_pe_delay_import::Machine::I386 {
            ((data, 0), (data, 0))
        } else {
            (
                reserve::<{ IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ }>(
                    par,
                    sections,
                    &mut moved_zeros,
                    b".pdata",
                    4,
                    imports.delay.dlls.len() as u64
                        * if imports.delay.machine == bald_pe_delay_import::Machine::Arm64 { 8 } else { 12 },
                ),
                reserve::<{ IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ }>(
                    par,
                    sections,
                    &mut moved_zeros,
                    b".xdata",
                    4,
                    imports.delay.unwind_size(),
                ),
            )
        };
        Some(crate::DelayLayout { data, writable, writable_off, text, text_off, pdata, pdata_off, xdata, xdata_off })
    };
    let mut order = output_order_with_text(&sections.outsecs, text_idx);
    sort_by_section_layout(&mut order, &sections.outsecs, opts.section_layout);
    Ok(SyntheticPlan {
        moved_zeros,
        thunk_offsets,
        delay_layout,
        thunk_base,
        text_idx,
        idata_section,
        edata_idx,
        debug_plan,
        arm64_range_thunks,
        islands,
        order,
    })
}

/// lld-link puts the sections that a `/SECTIONLAYOUT` file lists first, in
/// its order, then the unlisted ones.
pub fn sort_by_section_layout(order: &mut [OutputSectionId], outsecs: &[OutSec], layout: &[Vec<u8>]) {
    if layout.is_empty() {
        return;
    }
    let mut ranks: FxHashMap<&[u8], usize> = FxHashMap::default();
    for (rank, name) in layout.iter().enumerate() {
        ranks.entry(name).or_insert(rank);
    }
    order.sort_by_cached_key(|id| ranks.get(outsecs[id.index()].name.as_slice()).copied().unwrap_or(usize::MAX));
}

fn reserve_import_thunks(
    sections: &mut SectionPlan<'_>,
    thunk_symbols: &[BString],
    (thunk_size, gnu_ld): (u64, bool),
    opts: SyntheticOptions<'_>,
    targets: &FxHashSet<&[u8]>,
) -> (u64, Option<OutputSectionId>, Vec<u64>) {
    let mut text_idx = sections.out_index.get(b".text".as_slice()).copied();
    if thunk_symbols.is_empty() {
        return (0, text_idx, Vec::new());
    }
    let index = *text_idx.get_or_insert_with(|| {
        add_output_section::<true>(
            sections,
            b".text",
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ,
            16,
            0,
        )
    });
    let padding = u64::from(opts.function_pad_min);
    let alignment = if gnu_ld || opts.machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64 {
        16
    } else if opts.machine == IMAGE_FILE_MACHINE_ARM64 {
        4
    } else {
        1
    };
    let base = align_up(sections.outsecs[index.index()].size + padding, alignment);
    let tail = if gnu_ld {
        thunk_size
    } else if opts.machine == IMAGE_FILE_MACHINE_ARM64 {
        12
    } else {
        6
    };
    let mut offsets = Vec::new();
    let end = if opts.guard_cf {
        let mut next = base;
        for name in thunk_symbols {
            let at = align_up(next, if targets.contains(name.as_slice()) { alignment.max(16) } else { alignment });
            offsets.push(at - base);
            next = at + thunk_size;
        }
        base + offsets.last().copied().unwrap_or(0) + tail
    } else {
        base + (thunk_symbols.len() as u64 - 1) * thunk_size + tail
    };
    sections.outsecs[index.index()].size = end;
    sections.outsecs[index.index()].has_raw = true;
    sections.outsecs[index.index()].initialized_size = None;
    (base, text_idx, offsets)
}
fn add_idata_section(sections: &mut SectionPlan<'_>, imports: &ImportPlan<'_>, gnu: bool) -> Option<IdataSection> {
    if let Some(out) = imports.mixed_out {
        return Some(IdataSection::Mixed(out));
    }
    (imports.idata.size > 0).then(|| {
        IdataSection::Short(add_output_section::<false>(
            sections,
            b".idata",
            IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | if gnu { 0 } else { IMAGE_SCN_MEM_WRITE },
            if gnu { 8 } else { 4 },
            imports.idata.size,
        ))
    })
}
fn add_edata_section(sections: &mut SectionPlan<'_>, exports: &ExportPlan) -> Option<OutputSectionId> {
    exports.edata.as_ref().map(|edata| {
        add_output_section::<false>(
            sections,
            b".edata",
            IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
            // Unaligned, as lld-link's export chunks are where `.edata`
            // merges into `.rdata`; GNU ld keeps it a page-aligned section.
            1,
            edata.size,
        )
    })
}
fn add_debug_section(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    imports: &[ShortImport],
    sections: &mut SectionPlan<'_>,
    opts: SyntheticOptions<'_>,
) -> Result<Option<DebugPlan>> {
    let ex = opts.ex_dll_characteristics;
    let unsigned_record = opts.pdb_path.is_none() && !opts.build_id.enabled() && opts.debug_record;
    let build_id_only = opts.pdb_path.is_none() && opts.build_id.enabled() || unsigned_record;
    if opts.pdb_path.is_none() && !build_id_only && ex == 0 && !opts.repro {
        return Ok(None);
    }
    let path = opts.pdb_path.unwrap_or("");
    let native_path = bald_input_file_name::decode(path);
    if native_path.contains(&0) {
        bail!("PDB path contains a NUL byte");
    }
    let name: &'static [u8] = if opts.separate_debug_directory {
        b".cvinfo"
    } else if opts.gnu_debug_directory {
        b".buildid"
    } else {
        b".rdata"
    };
    let index = match sections.out_index.get(name) {
        Some(&index) => index,
        None => add_output_section::<true>(sections, name, IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ, 4, 0),
    };
    let directory_off = align_up(sections.outsecs[index.index()].size, 4);
    let has_record = opts.pdb_path.is_some() || build_id_only;
    let directory_size = (u32::from(has_record) + u32::from(ex != 0) + u32::from(opts.repro)) * 28;
    let record_off = directory_off + u64::from(directory_size);
    let record_size = if !has_record {
        0
    } else {
        24usize
            .checked_add(native_path.len())
            .and_then(|size| size.checked_add(1))
            .and_then(|size| u32::try_from(size).ok())
            .context("PDB path is too long for a CodeView record")?
    };
    let cet_off = (ex != 0).then(|| align_up(record_off + u64::from(record_size), 4));
    let output = &mut sections.outsecs[index.index()];
    output.chars |= IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ;
    output.align = output.align.max(4);
    output.size = cet_off.map_or(record_off + u64::from(record_size), |off| off + 4);
    output.has_raw = true;
    output.initialized_size = None;
    // Read whole for it, the objects took a large link 80 ms: most of what
    // is in them is copies that the link drops. An image without a signed
    // record has no GUID; an incremental link's record has the digests.
    let signed = has_record && !unsigned_record;
    let (hashed, object_digests) = if opts.guid_of_pdb || !signed && !opts.incremental {
        Default::default()
    } else {
        codeview_guid_and_digests(par, objects, imports)
    };
    let guid = opts.build_id.fixed_guid().unwrap_or(hashed);
    Ok(Some(DebugPlan {
        directory_size,
        cet_off,
        timestamp: opts.timestamp,
        out: index,
        directory_off,
        record_off,
        record_size,
        guid,
        object_digests,
        pdb_path: path.to_owned(),
        ex_characteristics: ex,
        build_id_only,
        unsigned_record,
    }))
}
fn reserve_arm64_range_thunks(
    objects: &[CoffObject<'_>],
    sections: &mut SectionPlan<'_>,
    text_idx: &mut Option<OutputSectionId>,
    (section_align, unresolved, imports): (u64, Unresolved<'_>, &ImportThunks<'_>),
    thunk_base: &mut u64,
    islands: &mut bald_pe_range_thunks::Islands<'_>,
) -> Result<RangeThunks> {
    let extra = if text_idx.is_none() { section_align } else { 0 } + imports.growth;
    let sites = bald_pe_range_thunks::sites(
        objects,
        sections,
        (extra, islands.slotted.is_some()),
        section_align,
        unresolved,
        (imports, *thunk_base),
    )?;
    if sites.is_empty() {
        return Ok(FxHashMap::default());
    }
    let index = *text_idx.get_or_insert_with(|| {
        add_output_section::<true>(
            sections,
            b".text",
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ,
            4,
            0,
        )
    });
    // An ARM64EC image's islands must not move a code range off its page.
    let leads = objects
        .iter()
        .any(|object| bald_coff_types::is_arm64ec(object.header.machine))
        .then(|| bald_pe_arm64ec_order::range_leads(objects, &sections.placements, &sections.outsecs));
    let mut thunks = bald_pe_range_thunks::place(objects, sections, index, sites, thunk_base, imports, islands)?;
    if let Some(leads) = &leads {
        bald_pe_arm64ec_order::realign(objects, &mut sections.placements, &mut sections.outsecs, &mut thunks, leads);
    }
    let output = &mut sections.outsecs[index.index()];
    output.align = output.align.max(4);
    output.chars |= IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ;
    output.has_raw = true;
    output.initialized_size = None;
    Ok(thunks)
}
fn add_output_section<const INDEX_BY_NAME: bool>(
    sections: &mut SectionPlan<'_>,
    name: &'static [u8],
    chars: u32,
    align: u64,
    size: u64,
) -> OutputSectionId {
    sections.outsecs.push(OutSec::unplaced(name, chars, align, size, true));
    let index = OutputSectionId::from_usize_unchecked(sections.outsecs.len() - 1);
    if INDEX_BY_NAME {
        sections.out_index.insert(name, index);
    }
    index
}
pub fn order_gnu_sections(outsecs: &[OutSec], order: &mut [OutputSectionId]) {
    bald_pe_section_placement::output_order::order_gnu_sections(outsecs, order);
}
pub fn output_order_with_text(outsecs: &[OutSec], text: Option<OutputSectionId>) -> Vec<OutputSectionId> {
    bald_pe_section_placement::output_order::output_order_with_text(outsecs, text)
}

fn reserve<const CHARS: u32>(
    par: &bald_par::Par,
    sections: &mut SectionPlan<'_>,
    zeros: &mut zeros::Moves<'_>,
    name: &'static [u8],
    align: u64,
    size: u64,
) -> (OutputSectionId, u64) {
    let chars = CHARS;
    let index = sections
        .out_index
        .get(name)
        .copied()
        .unwrap_or_else(|| add_output_section::<true>(sections, name, chars, align, 0));
    let offset = zeros.append(par, sections, index, align, size);
    let section = &mut sections.outsecs[index.index()];
    // An ordinary /MERGE can already have redirected this name. Reserving
    // synthetic storage must keep the destination's explicit permissions,
    // just as moving the ordinary contributions did.
    if section.name == name {
        section.chars |= chars;
    }
    (index, offset)
}

#[test]
fn listed_sections_come_first_and_equal_names_keep_their_order() {
    let names = |list: &str| list.split(' ').map(|name| name.as_bytes().to_vec()).collect::<Vec<_>>();
    let outsecs: Vec<OutSec> =
        names(".text .a .b .a .c .rdata .b").iter().map(|name| OutSec::unplaced(name, 0, 1, 0, true)).collect();
    let sorted = |layout: &[Vec<u8>]| {
        let mut order: Vec<_> = (0..outsecs.len()).map(OutputSectionId::from_usize_unchecked).collect();
        sort_by_section_layout(&mut order, &outsecs, layout);
        order.into_iter().map(|id| id.index()).collect::<Vec<_>>()
    };
    assert_eq!(sorted(&[]), [0, 1, 2, 3, 4, 5, 6]);
    // The first of a name's lines counts.
    assert_eq!(sorted(&names(".c .b .none .a .b .c .text")), [4, 2, 6, 1, 3, 0, 5]);
}
