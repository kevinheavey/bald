//! The order of the output sections of a GNU link without a linker script or options that place sections.
//! `bald_layout_assign_section_order::order_sections` handles the others, and gives the same result here.
use bald_elf_types::SHF_TLS;
use bald_layout_builtin_order::sort;
use bald_layout_builtin_step::relro::{RankRules, linked_rank};
use bald_layout_gnu_notes::place;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_order::rank::section_rank;

/// Rank and order the sections. The first thread-local one gets the alignment of its whole block.
///
/// `input_ranks` is for [`place`].
pub fn arrange(
    outsecs: &mut [OutputSection],
    rules: RankRules,
    machine: u16,
    shared: bool,
    input_ranks: impl FnOnce() -> Vec<usize>,
) -> Vec<OutputSectionId> {
    let (mut order, align) = rank(outsecs, rules);
    sort::<false>(outsecs, &mut order, None, machine);
    let order = place(outsecs, &order, shared, input_ranks);
    align_threads(outsecs, &order, align);
    order
}

/// Rank the sections. The result is their numbers, and the strictest alignment of a thread-local one.
fn rank(outsecs: &mut [OutputSection], rules: RankRules) -> (Vec<OutputSectionId>, u64) {
    let mut order = Vec::with_capacity(outsecs.len());
    let mut align = 0;
    let mut i = 0;
    while i < outsecs.len() {
        let section = &mut outsecs[i];
        let rank = section_rank(&section.name, section.flags, section.sh_type);
        section.rank = linked_rank(rank, &section.name, section.flags, section.sh_type, rules) as u16;
        if section.flags & SHF_TLS != 0 && section.align > align {
            align = section.align;
        }
        order.push(OutputSectionId::from_usize_unchecked(i));
        i += 1;
    }
    (order, align)
}

fn align_threads(outsecs: &mut [OutputSection], order: &[OutputSectionId], align: u64) {
    let mut i = 0;
    while i < order.len() {
        let section = &mut outsecs[order[i].index()];
        if section.flags & SHF_TLS != 0 {
            if section.align < align {
                section.align = align;
            }
            return;
        }
        i += 1;
    }
}
