//! Links whose sections `bald_layout_default_order` sorts.
use super::{OrderOptions, input_ranks, store_relro_zeros};
use bald_elf_types::Arch;
use bald_layout_builtin_step::relro::RankRules;
use bald_layout_merge_types::{FragMap, OutputSection, OutputSectionId};
use bald_layout_placement::Placement;

pub fn rules(opts: &OrderOptions<'_>) -> RankRules {
    RankRules {
        lld: opts.lld,
        now: opts.now,
        scripted: opts.script.is_some(),
        ppc64: opts.arch.is_ppc64(),
        ppc32: matches!(opts.arch, Arch::Ppc32),
        aarch64: opts.arch.is_aarch64(),
    }
}

pub fn applies(opts: &OrderOptions<'_>) -> bool {
    let control = opts.control;
    !opts.lld
        && opts.script.is_none()
        && opts.section_start.is_empty()
        && control.section_order.is_empty()
        && control.ldata_segment.is_none()
        && !(control.gnu_rosegment && control.script_separate_code(opts.arch))
        && !opts.headerless
        && !opts.arch.is_ppc64()
}

pub fn order(
    outsecs: &mut [OutputSection],
    placements: &[&mut [Placement]],
    merge: &[FragMap<'_>],
    opts: &OrderOptions<'_>,
) -> Vec<OutputSectionId> {
    store_relro_zeros(outsecs);
    let count = outsecs.len();
    bald_layout_default_order::arrange(outsecs, rules(opts), opts.arch.e_machine(), opts.shared, || {
        input_ranks(count, placements, merge)
    })
}
