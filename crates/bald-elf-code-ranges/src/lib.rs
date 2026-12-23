//! The code of ELF input sections, as their mapping symbols (`$x`, `$a`,
//! `$t`, `$d`) divide it from data.

use anyhow::Result;
use bald_aarch64_errata::mapping_symbol;
use bald_input_types::FileRef;

/// The code ranges `(section, start, end)` of `sections` (sorted), sorted,
/// from the `$x`/`$d` mapping symbols as lld reads them: in address order,
/// with repeats of one kind and a leading data symbol dropped. A section
/// without mapping symbols has no code range.
pub fn code_ranges(obj: FileRef, sections: &[usize]) -> Result<Vec<(usize, usize, usize)>> {
    code_ranges_by(obj, sections, mapping_symbol)
}

/// `code_ranges`, with `mapping` saying which mapping symbols open code.
pub fn code_ranges_by(
    obj: FileRef,
    sections: &[usize],
    mapping: fn(&[u8]) -> Option<bool>,
) -> Result<Vec<(usize, usize, usize)>> {
    let mut symbols: Vec<(usize, u64, bool)> = Vec::new();
    for (index, symbol) in obj.symbols.iter().enumerate().take(obj.first_global).skip(1) {
        if obj.sym_name_tail(symbol).first() != Some(&b'$') {
            continue;
        }
        let Some(code) = mapping(obj.sym_name(symbol)) else {
            continue;
        };
        let Some(section) = obj.sym_real_section(index) else {
            continue;
        };
        if sections.binary_search(&section.index()).is_ok() {
            symbols.push((section.index(), symbol.st_value, code));
        }
    }
    // Stable: equal addresses keep symbol-table order, as in lld.
    symbols.sort_by_key(|&(section, value, _)| (section, value));
    let mut ranges = Vec::new();
    for run in symbols.chunk_by(|a, b| a.0 == b.0) {
        let section = run[0].0;
        let size = obj.section_bytes(section)?.len();
        let mut kinds: Vec<(u64, bool)> = Vec::with_capacity(run.len());
        for &(_, value, code) in run {
            if kinds.last().is_none_or(|&(_, last)| last != code) {
                kinds.push((value, code));
            }
        }
        let first = usize::from(kinds.first().is_some_and(|&(_, code)| !code));
        for pair in kinds[first..].chunks(2) {
            let start = pair[0].0 as usize;
            let end = pair.get(1).map_or(size, |&(value, _)| value as usize);
            ranges.push((section, start.min(size), end.min(size)));
        }
    }
    Ok(ranges)
}

/// 32-bit ARM's mapping symbols, as the Cortex-A8 scan reads them: `$t`
/// opens Thumb code, `$a` and `$d` close it.
pub fn thumb_mapping_symbol(name: &[u8]) -> Option<bool> {
    match name {
        [b'$', kind @ (b't' | b'a' | b'd')] => Some(*kind == b't'),
        [b'$', kind @ (b't' | b'a' | b'd'), b'.', ..] => Some(*kind == b't'),
        _ => None,
    }
}

/// 32-bit ARM's mapping symbols for the VFP11 scan: `$a` opens ARM code,
/// `$t` and `$d` close it.
pub fn arm_mapping_symbol(name: &[u8]) -> Option<bool> {
    thumb_mapping_symbol(name).map(|thumb| !thumb && name[1] == b'a')
}
