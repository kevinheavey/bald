//! ld.lld relaxes `adrp xN, sym` + `add xN, xN, :lo12:sym` to `nop` +
//! `adr xN, sym` when sym is within reach of the ADR. The retained records
//! then describe the new instructions: none on the NOP, and
//! R_AARCH64_ADR_PREL_LO21 on the ADR (LLD #66900 kept the ADRP/ADD types).

use bald_elf_types::{R_AARCH64_ADR_PREL_LO21, R_AARCH64_NONE};
use bald_reloc_records::Relocations;

/// The record type for relocation `index` once its pair is relaxed, given
/// the target's address `symbol` (`None` when it has none, as for an
/// unresolved weak reference) and the output address `place` of the
/// relocated instruction.
pub fn relaxed_type(
    relas: &Relocations<'_>,
    index: usize,
    section: &[u8],
    symbol: Option<i64>,
    place: i64,
) -> Option<u32> {
    let symbol = symbol?;
    let (first, _) = bald_aarch64_got_relax::adr_pair::<false>(relas, index, section)?.parts();
    let adr_place = place.wrapping_add(if first { 4 } else { 0 });
    (-(1 << 20)..(1 << 20)).contains(&symbol.wrapping_sub(adr_place)).then_some(if first {
        R_AARCH64_NONE
    } else {
        R_AARCH64_ADR_PREL_LO21
    })
}
