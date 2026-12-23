//! Which of two `.bss` layouts a link used, for the placement model.
#![forbid(unsafe_code)]

use bald_validate_elf::Elf;

/// Whether `.bss` holds each file's contributions as one block at their
/// strongest alignment, rather than each section placed on its own. NOBITS
/// has no padding to tell the two apart when both extents fit. Bald places
/// each section on its own, as the reference linkers do; before its parallel
/// binning (bald_layout_bin_core) did, links of 8,192 sections had blocks. In
/// GNU mode the final word rounding can absorb a block's gap (bald-elf's own
/// .bss), and in LLD mode a gap can move (Clang debug's ordinary .bss put one
/// in front of a 32-byte-aligned COMDAT section and came to the same extent).
/// `extents` are the ordinary and block extents; `apart` the members the two
/// place differently, with both offsets, in input order. A symbol of the
/// first such member decides; without one, each section is on its own. Every
/// symbol and relocation is then checked against the choice.
pub fn blocks(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    gnu: bool,
    (ordinary, grouped): (u64, u64),
    apart: impl IntoIterator<Item = ((usize, usize), u64, u64)>,
) -> bool {
    let Some((index, out)) = image.sections.iter().enumerate().find(|(_, s)| s.name == b".bss") else {
        return false;
    };
    let fits = |extent: u64| {
        if gnu {
            out.addr.checked_add(extent).and_then(|v| v.checked_next_multiple_of(8)) == out.addr.checked_add(out.size)
        } else {
            out.size == extent
        }
    };
    if !fits(ordinary) || !fits(grouped) {
        return !fits(ordinary);
    }
    for ((file, member), plain, block) in apart {
        let defined = objects[file].symbols.iter().filter(|s| s.section == member && s.kind != 3 && s.kind != 4);
        for symbol in defined.filter(|s| !s.name.is_empty()) {
            let placed = |start: u64| {
                let address = out.addr.checked_add(start).and_then(|a| a.checked_add(symbol.value));
                image.symbols.iter().any(|s| s.name == symbol.name && s.section == index && Some(s.value) == address)
            };
            match (placed(plain), placed(block)) {
                (true, false) => return false,
                (false, true) => return true,
                _ => {}
            }
        }
    }
    false
}
