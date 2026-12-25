//! Links whose sections `bald_layout_default_order` sorts.
use super::OrderOptions;
use bald_elf_types::Arch;
use bald_layout_builtin_step::relro::RankRules;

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
