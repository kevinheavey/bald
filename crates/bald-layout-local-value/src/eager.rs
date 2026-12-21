//! Serial value and flag assignment for the local prefix of an ELF symbol table.
use bald_elf_types::{STT_SECTION, STT_TLS};
use bald_input_types::SymbolValue;
use bald_input_types::symbol_flags::{DISCARDED, MERGE, SMALL_ADDRESS_LIMIT, TLS, WIDE_ADDRESS};
use bald_layout_placement::{DROPPED, MERGE_SEC, PlacementTarget};
use std::mem::MaybeUninit;

/// Let the visitor write the two slots in place. A dropped local can
/// leave its zero-filled value untouched, but must initialize the flag.
pub trait Visitor {
    fn visit(&mut self, index: usize, value: &mut SymbolValue, flag: &mut MaybeUninit<u8>);
}

impl<F: FnMut(usize, &mut SymbolValue, &mut MaybeUninit<u8>)> Visitor for F {
    #[inline(always)]
    fn visit(&mut self, index: usize, value: &mut SymbolValue, flag: &mut MaybeUninit<u8>) {
        self(index, value, flag);
    }
}

/// The serial local prefix, including the null symbol. Aeneas can
/// track both mutable outputs of Visitor::visit through the loop.
#[inline(always)]
pub fn assign(count: usize, values: &mut [SymbolValue], flags: &mut [MaybeUninit<u8>], mut visitor: impl Visitor) {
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
) -> MaybeUninit<u8> {
    let (merge, dropped) = match target {
        Some(out) => (symbol_type == STT_SECTION && out == MERGE_SEC, out == DROPPED),
        None => (false, false),
    };
    MaybeUninit::new(
        (u8::from(merge) * MERGE)
            | (u8::from(dropped) * DISCARDED)
            | (u8::from(symbol_type == STT_TLS && !undefined) * TLS)
            | (u8::from(WIDE && value.resolved_value() >= SMALL_ADDRESS_LIMIT) * WIDE_ADDRESS),
    )
}

#[cfg(test)]
mod tests {
    use super::{DISCARDED, DROPPED, MERGE, MERGE_SEC, MaybeUninit, SMALL_ADDRESS_LIMIT, STT_SECTION, STT_TLS};
    use super::{SymbolValue, TLS, WIDE_ADDRESS, assign, flags};

    #[test]
    fn serial_prefix_preserves_the_global_suffix() {
        let mut values = [SymbolValue::ZERO; 5];
        let mut bytes = [MaybeUninit::new(0xff); 5];
        values[4] = SymbolValue::resolved(91);
        let mut visited = Vec::new();
        let visit = |i, value: &mut SymbolValue, flag: &mut MaybeUninit<u8>| {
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
        // SAFETY: all five slots started initialized and flags always returns a present byte.
        assert_eq!(unsafe { bytes.assume_init_ref() }, [0, MERGE, DISCARDED, TLS | WIDE_ADDRESS, 0xff]);
    }
}
