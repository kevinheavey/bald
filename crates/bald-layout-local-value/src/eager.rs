//! Serial value and flag assignment for the local prefix of an ELF symbol table.
use bald_elf_types::{STT_SECTION, STT_TLS};
use bald_input_types::symbol_flags::{DISCARDED, MERGE, SMALL_ADDRESS_LIMIT, TLS, WIDE_ADDRESS};
use bald_input_types::{ObjectFile, SectionId, SymbolValue};
use bald_layout_placement::{DROPPED, MERGE_SEC, Placement, PlacementTarget};

/// Let the visitor write the two slots in place. A dropped local can
/// leave its zero-filled value untouched. Each flag starts at zero.
pub trait Visitor {
    fn visit(&mut self, index: usize, value: &mut SymbolValue, flag: &mut u8);
}

impl<F: FnMut(usize, &mut SymbolValue, &mut u8)> Visitor for F {
    #[inline(always)]
    fn visit(&mut self, index: usize, value: &mut SymbolValue, flag: &mut u8) {
        self(index, value, flag);
    }
}

/// The serial local prefix, including the null symbol. Aeneas can
/// track both mutable outputs of Visitor::visit through the loop.
#[inline(always)]
pub fn assign(count: usize, values: &mut [SymbolValue], flags: &mut [u8], mut visitor: impl Visitor) {
    for index in 0..count {
        visitor.visit(index, &mut values[index], &mut flags[index]);
    }
}

#[inline(always)]
pub fn flags<const WIDE: bool>(
    symbol_type: u8,
    undefined: bool,
    target: Option<PlacementTarget>,
    value: &SymbolValue,
) -> u8 {
    let (merge, dropped) = match target {
        Some(out) => (symbol_type == STT_SECTION && out == MERGE_SEC, out == DROPPED),
        None => (false, false),
    };
    (u8::from(merge) * MERGE)
        | (u8::from(dropped) * DISCARDED)
        | (u8::from(symbol_type == STT_TLS && !undefined) * TLS)
        | (u8::from(WIDE && value.resolved_value() >= SMALL_ADDRESS_LIMIT) * WIDE_ADDRESS)
}

/// Assign the two relocation slots without IFUNCs or relaxation.
/// The record writer also needs the placement and frame liveness.
#[inline(always)]
pub fn visit<'a, const WIDE: bool>(
    layout: super::LocalLayout<'a, '_>,
    file_index: usize,
    object: &ObjectFile<'_>,
    index: usize,
    value: &mut SymbolValue,
    flag: &mut u8,
) -> (Option<(SectionId, &'a Placement)>, bool) {
    let (address, placed, dropped) = super::evaluate(layout, file_index, object, index);
    *value = SymbolValue::resolved(address);
    let symbol = &object.symbols[index];
    let target = placed.map(|(_, p)| p.out_sec);
    *flag = flags::<WIDE>(symbol.sym_type(), symbol.is_undef(), target, value);
    (placed, dropped)
}

/// Tiny tables have a fixed shape even when the FILE record is stripped.
pub enum SingleValues {
    Bare([SymbolValue; 2]),
    WithFile([SymbolValue; 3]),
}

#[inline(always)]
pub fn single_values(file_local: bool, file: SymbolValue, global: SymbolValue) -> SingleValues {
    if file_local {
        SingleValues::WithFile([SymbolValue::ZERO, file, global])
    } else {
        SingleValues::Bare([SymbolValue::ZERO, global])
    }
}

/// Static flag slices for a null local, an optional FILE local and
/// one ordinary global. FILE is absolute and usually zero, but a
/// nonzero value needs the same reach check as in the full walk.
#[inline(always)]
pub fn single_flags<const WIDE: bool>(
    file_local: bool,
    file_value: &SymbolValue,
    value: &SymbolValue,
) -> &'static [u8] {
    let file_wide = WIDE && file_value.resolved_value() >= SMALL_ADDRESS_LIMIT;
    let global_wide = WIDE && value.resolved_value() >= SMALL_ADDRESS_LIMIT;
    match (file_local, file_wide, global_wide) {
        (true, true, true) => &[0, WIDE_ADDRESS, WIDE_ADDRESS],
        (true, true, false) => &[0, WIDE_ADDRESS, 0],
        (true, false, true) => &[0, 0, WIDE_ADDRESS],
        (true, false, false) => &[0, 0, 0],
        (false, _, true) => &[0, WIDE_ADDRESS],
        (false, _, false) => &[0, 0],
    }
}

#[cfg(test)]
mod tests {
    use super::{DISCARDED, DROPPED, MERGE, MERGE_SEC, SMALL_ADDRESS_LIMIT, STT_SECTION, STT_TLS};
    use super::{SingleValues, SymbolValue, TLS, WIDE_ADDRESS, assign, flags, single_flags, single_values};

    #[test]
    fn single_global_occupies_the_last_input_slot() {
        let file = SymbolValue::resolved(3);
        let global = SymbolValue::resolved(7);
        assert!(matches!(single_values(false, file, global),
            SingleValues::Bare([SymbolValue::ZERO, last]) if last == global));
        assert!(matches!(single_values(true, file, global),
            SingleValues::WithFile([SymbolValue::ZERO, middle, last]) if middle == file && last == global));
    }

    #[test]
    fn single_global_marks_wide_file_and_global_independently() {
        let low = SymbolValue::resolved(SMALL_ADDRESS_LIMIT - 1);
        let high = SymbolValue::resolved(SMALL_ADDRESS_LIMIT);
        assert_eq!(single_flags::<true>(true, &high, &low), &[0, WIDE_ADDRESS, 0]);
        assert_eq!(single_flags::<true>(true, &low, &high), &[0, 0, WIDE_ADDRESS]);
        assert_eq!(single_flags::<true>(true, &high, &high), &[0, WIDE_ADDRESS, WIDE_ADDRESS]);
        assert_eq!(single_flags::<true>(true, &low, &low), &[0, 0, 0]);
        assert_eq!(single_flags::<true>(false, &low, &high), &[0, WIDE_ADDRESS]);
        assert_eq!(single_flags::<false>(true, &high, &high), &[0, 0, 0]);
    }

    #[test]
    fn serial_prefix_preserves_the_global_suffix() {
        let mut values = [SymbolValue::ZERO; 5];
        let mut bytes = [0xff; 5];
        values[4] = SymbolValue::resolved(91);
        let mut visited = Vec::new();
        let visit = |i, value: &mut SymbolValue, flag: &mut u8| {
            visited.push(i);
            match i {
                0 => *flag = flags::<true>(0, true, None, value),
                1 => *flag = flags::<true>(STT_SECTION, false, Some(MERGE_SEC), value),
                2 => *flag = flags::<true>(STT_SECTION, false, Some(DROPPED), value),
                _ => {
                    *value = SymbolValue::resolved(SMALL_ADDRESS_LIMIT);
                    *flag = flags::<true>(STT_TLS, false, None, value);
                }
            }
        };
        assign(4, &mut values, &mut bytes, visit);
        assert_eq!(visited, [0, 1, 2, 3]);
        assert_eq!(values.map(SymbolValue::resolved_value), [0, 0, 0, SMALL_ADDRESS_LIMIT, 91]);
        assert_eq!(bytes, [0, MERGE, DISCARDED, TLS | WIDE_ADDRESS, 0xff]);
    }
}
