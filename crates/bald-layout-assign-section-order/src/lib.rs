//! The order of a layout's output sections: their ranks, the built-in or
//! script order, and the TLS block's alignment.
mod ordinary;

use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::Magic;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
use bald_layout_builtin_order::sort;
use bald_layout_builtin_step::relro::{linked_rank, ppc64_table};
use bald_layout_control::{LayoutControl, SeparateCode};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Placement;
use bald_layout_script_order::rank::section_rank;
use bald_layout_script_order::{anchors, fed_sections, insert_order, order_keys};
use bald_layout_user_placement as user_placement;
use bald_script_sections::Sections;

/// The section options that ordering output sections reads.
#[derive(Clone, Copy)]
pub struct OrderOptions<'a> {
    pub script: Option<&'a Sections>,
    pub control: &'a LayoutControl,
    pub section_start: &'a [(String, u64)],
    pub orphan_diagnostics: bald_layout_orphan_diagnostics::Options,
    pub arch: Arch,
    /// GNU ld's `armelf`.
    pub bare_arm: bool,
    pub magic: Magic,
    pub page_size: u64,
    pub lld: bool,
    pub shared: bool,
    pub headerless: bool,
    pub execute_only: bool,
    pub now: bool,
    /// In LLD mode, which empty descriptions the script keeps.
    pub retention: Option<&'a bald_script_empty_policy::Retention>,
    /// The output that holds this link's common symbols.
    pub commons: Option<OutputSectionId>,
}

/// GNU ld stores the zeros of `.data.rel.ro` if stored sections that RELRO protects follow it in its script. Otherwise the
/// slots of the GOT would need another segment, where RELRO does not cover them.
fn store_relro_zeros(outsecs: &mut [OutputSection]) {
    let zeros = |section: &OutputSection| section.is_nobits() && section.name.as_ref() == b".data.rel.ro";
    let Some(index) = outsecs.iter().position(zeros) else { return };
    let follows = |section: &OutputSection| {
        section.size != 0
            && !section.is_nobits()
            && matches!(section.name.as_ref(), b".dynamic" | b".got" | b".got.plt")
    };
    if outsecs.iter().any(follows) {
        outsecs[index].sh_type = bald_elf_types::SHT_PROGBITS;
    }
}

pub type SectionOrder = (Vec<OutputSectionId>, Vec<i64>, Option<(OutputSectionId, u64)>);
/// Rank and order the output sections, the script's anchors among them,
/// and the first TLS section's alignment to restore once it is placed.
pub fn order_sections(
    diagnostics: &Diagnostics,
    outsecs: &mut [OutputSection],
    placements: &[&mut [Placement]],
    merge: &[bald_layout_merge_types::FragMap<'_>],
    opts: &OrderOptions<'_>,
    input_types: &[(OutputSectionId, u32)],
    input_writable: &[OutputSectionId],
) -> Result<SectionOrder> {
    if ordinary::applies(opts) {
        return Ok((ordinary::order(outsecs, placements, merge, opts), Vec::new(), None));
    }
    general(diagnostics, outsecs, placements, merge, opts, input_types, input_writable)
}

/// For [`bald_layout_gnu_notes::place`]: notes of shared libraries go where their inputs put them.
fn input_ranks(
    count: usize,
    placements: &[&mut [Placement]],
    merge: &[bald_layout_merge_types::FragMap<'_>],
) -> Vec<usize> {
    let inputs = placements.iter().flat_map(|file| file.iter()).filter_map(|p| {
        p.out_sec
            .output_section()
            .or_else(|| (p.out_sec == bald_layout_placement::MERGE_SEC).then(|| merge[p.merge_map().index()].outsec))
    });
    bald_layout_gnu_notes::input_ranks(count, inputs)
}

/// The order of a link that `ordinary::applies` refuses.
fn general(
    diagnostics: &Diagnostics,
    outsecs: &mut [OutputSection],
    placements: &[&mut [Placement]],
    merge: &[bald_layout_merge_types::FragMap<'_>],
    opts: &OrderOptions<'_>,
    input_types: &[(OutputSectionId, u32)],
    input_writable: &[OutputSectionId],
) -> Result<SectionOrder> {
    let OrderOptions { script, control, section_start, .. } = *opts;
    let text_start = script.is_none() && section_start.iter().any(|(name, _)| name == ".text");
    let move_large_data =
        text_start || !opts.lld && script.is_none() && section_start.iter().any(|(name, _)| name == ".lrodata");
    let mut large_code = false;
    // INSERT keeps GNU's default script, whose ppc64 `.got` is ALIGN(256).
    let default_script = script.is_none_or(|sc| sc.insert().is_some());
    if !opts.lld && default_script {
        store_relro_zeros(outsecs);
    }
    let rules = ordinary::rules(opts);
    let starts = bald_layout_builtin_segments::starts::Starts::new(section_start);
    for osec in &mut *outsecs {
        large_code |= osec.flags & (0x1000_0000 | SHF_EXECINSTR) == 0x1000_0000 | SHF_EXECINSTR;
        osec.rank = user_placement::large_data_rank(control, &osec.name, move_large_data)
            .unwrap_or_else(|| section_rank(&osec.name, osec.flags, osec.sh_type)) as u16;
        if !opts.lld && default_script && opts.arch.is_ppc64() && osec.name.as_ref() == b".got" {
            osec.align = osec.align.max(256);
        }
        // `.persistent : ALIGN(32 / 8)` comes before `__bss_start__`, from
        // which startup code clears whole words.
        if !opts.lld && default_script && opts.bare_arm && osec.name.as_ref() == b".bss" && osec.size != 0 {
            osec.align = osec.align.max(4);
        }
        if !opts.lld
            && script.is_none()
            && opts.arch.is_ppc64()
            && osec.flags & (SHF_ALLOC | SHF_WRITE) == SHF_ALLOC | SHF_WRITE
            && ppc64_table(&osec.name)
        {
            osec.align = osec.align.max(8);
        }
        osec.rank = linked_rank(u32::from(osec.rank), &osec.name, osec.flags, osec.sh_type, rules) as u16;
        if !opts.lld
            && script.is_none()
            && !osec.inputs.unique()
            && osec.flags & SHF_ALLOC != 0
            && starts.orphan(&osec.name)
        {
            osec.rank = 99;
        }
    }
    let mut order: Vec<OutputSectionId> = (0..outsecs.len()).map(OutputSectionId::from_usize_unchecked).collect();
    let mut script_anchors = Vec::new();
    match script {
        Some(sc) if sc.insert().is_none() => {
            let mut fed = fed_sections(outsecs, placements);
            if let Some(commons) = opts.commons.filter(|_| opts.lld) {
                fed[commons.index()] = true;
            }
            bald_layout_orphan_diagnostics::report(diagnostics, sc, outsecs, &fed, opts.orphan_diagnostics)?;
            bald_layout_script_orphan_inserts::require_orphans(sc, opts.arch, outsecs)?;
            let keys = order_keys(opts.arch, sc, outsecs, &fed, opts.retention, input_types, input_writable);
            script_anchors = anchors(&keys);
            order.sort_by_key(|section| keys[section.index()]);
            bald_layout_script_absorb::drop_absorbed(sc, outsecs, &fed, &mut order);
        }
        script => {
            if !opts.lld {
                sort::<false>(outsecs, &mut order, script.map(|s| s.z.now && !s.z.norelro), opts.arch.e_machine());
            }
            if opts.lld {
                bald_layout_builtin_order::sort_lld(outsecs, &mut order, opts.arch.e_machine(), opts.headerless, |s| {
                    bald_layout_builtin_step::relro::in_relro_for(s, opts.now, true)
                });
            }
            if opts.lld {
                bald_layout_builtin_order::sort_execute_only(outsecs, &mut order);
            }
            // INSERT augments the built-in order, read-only sections first included.
            if opts.lld
                && script.is_none_or(|sc| sc.insert().is_some())
                && control.builtin_separate_code(opts.arch, opts.execute_only) == SeparateCode::Off
                && !opts.headerless
            {
                bald_layout_builtin_order::sort_read_only_first(outsecs, &mut order);
            }
            if opts.lld && opts.headerless {
                bald_layout_builtin_order::sort_headerless(outsecs, &mut order);
            }
            if opts.lld && opts.arch == Arch::X86_64 && (large_code || control.lrodata_after_bss) {
                bald_layout_builtin_order::sort_large(outsecs, &mut order, control.lrodata_after_bss);
            }
            if !opts.lld {
                order = bald_layout_gnu_notes::place(outsecs, &order, opts.shared, || {
                    input_ranks(outsecs.len(), placements, merge)
                });
                if text_start
                    && opts.magic == Magic::Normal
                    && !opts.shared
                    && !opts.headerless
                    && control.section_order.is_empty()
                    && !section_start.iter().any(|(name, _)| name == ".note.gnu.property")
                {
                    bald_layout_gnu_notes::move_property_after_text(outsecs, &mut order);
                }
            }
            if let Some(sc) = script {
                insert_order(sc, (opts.arch, control.script_separate_code(opts.arch)), outsecs, &mut order)?;
                {
                    let mut fed = fed_sections(outsecs, placements);
                    // Merged strings fill a default section as surely as
                    // inputs do: a script section of its name does not
                    // absorb it (`.rodata` INSERTed beside the default one).
                    for map in merge.iter().filter(|map| !map.fragments().is_empty()) {
                        if let Some(slot) = fed.get_mut(map.outsec.index()) {
                            *slot = true;
                        }
                    }
                    bald_layout_script_absorb::drop_absorbed(sc, outsecs, &fed, &mut order);
                }
            }
            if !control.section_order.is_empty() {
                user_placement::order::sort(&control.section_order, outsecs, &mut order)?;
            }
            if opts.lld && script.is_none_or(|sc| sc.insert().is_some()) && !section_start.is_empty() {
                bald_layout_builtin_order::address_first(outsecs, &mut order, section_start);
            }
        }
    }
    if !opts.lld && script.is_none() && control.gnu_rosegment && control.script_separate_code(opts.arch) {
        bald_layout_builtin_order::sort_rosegment(outsecs, &mut order);
    }
    let tls_align = outsecs.iter().filter(|s| s.flags & SHF_TLS != 0).map(|s| s.align).max();
    // ld.lld leaves an -N/-n image's TLS block unaligned when its strictest
    // section is not the first (the program's TP offsets are then wrong);
    // align the block there too, uncapped, as nothing is paged.
    let paged = opts.magic == Magic::Normal;
    let lld_tls = opts.lld
        && script.is_none_or(|script| {
            script.insert().is_some()
                || script.commands().iter().all(|command| command.output().is_none_or(|output| output.overwrite_orphan))
        });
    let mut restore_tls_align = None;
    if (!opts.lld || lld_tls)
        && !opts.headerless
        && let Some(align) = tls_align
        && let Some(&first) = order.iter().find(|section| outsecs[**section].flags & SHF_TLS != 0)
    {
        let osec = &mut outsecs[first];
        // LLD keeps the section's own sh_addralign; only its TLS image start
        // must meet the whole block's alignment in a paged code layout.
        restore_tls_align = lld_tls.then_some((first, osec.align));
        osec.align = osec.align.max(if lld_tls && paged { align.min(opts.page_size) } else { align });
    }
    Ok((order, script_anchors, restore_tls_align))
}
