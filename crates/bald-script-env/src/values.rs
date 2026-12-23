//! Output-section coordinates at the current evaluation point.
use crate::{DotProvenance, Env, SectionRef};

#[inline]
pub fn vma(env: &dyn Env, section: &SectionRef) -> u64 {
    env.section_ref(section).map_or(0, |(addr, _)| addr)
}
#[inline]
pub fn offset_end(env: &dyn Env, current_section: Option<&SectionRef>, section: &SectionRef) -> u64 {
    let (address, size) = env.section_ref(section).unwrap_or((0, 0));
    if current_section == Some(section) {
        return env.dot().wrapping_sub(address);
    }
    match env.dot_provenance() {
        DotProvenance::EarlyOffset(owner) if &owner == section => 0,
        DotProvenance::Absolute | DotProvenance::Address(_) | DotProvenance::EarlyOffset(_) => size,
    }
}

/// `DATA_SEGMENT_RELRO_END(off, exp)` from its operand values, recording the
/// RELRO end the environment needs.
pub fn relro_end(env: &dyn Env, off: u64, exp: u64) -> u64 {
    if env.lld() {
        // lld returns the maximum-page boundary, but its RELRO
        // padding ends at the common-page boundary before that.
        let (dot, page) = (env.dot(), env.max_page_size().max(1));
        let end = dot.wrapping_add(page - 1) & !(page - 1);
        // lld clamps the common page size to the maximum.
        let common = env.common_page_size().clamp(1, page);
        let relro_end = dot.wrapping_add(common - 1) & !(common - 1);
        env.note_relro_end(dot, relro_end, dot);
        return end;
    }
    if !env.relro_enabled() {
        return exp;
    }
    use bald_script_relro_types::RelroAdjustment;
    if matches!(env.relro_adjustment(), Some(RelroAdjustment::Empty | RelroAdjustment::Unclosed)) {
        env.note_relro_end(exp, exp, exp);
        return exp;
    }
    let raw = exp.wrapping_add(off);
    // Match GNU ld >= 2.39: protect the final page on every kernel
    // page size up to DATA_SEGMENT_ALIGN's maximum, not just common.
    let page = env.data_segment_page_size().max(1);
    // BFD and LLD use mask rounding here, even for odd page sizes.
    let end = raw.wrapping_add(page - 1) & !(page - 1);
    env.note_relro_end(raw, end, exp);
    // The region ends `off` bytes into what follows (`.got.plt`'s head).
    end.wrapping_sub(off)
}
