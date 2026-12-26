//! The addresses of the symbols that objects define in their own sections.
//!
//! An address is a sum: the output section's, its input section's offset
//! there and the symbol's value. So it is worked out when something asks.
//! Kept for each of Debug Clang's 30 million symbol records, most of them in
//! sections that the link drops, the addresses took 240 MB and a pass over
//! every record.

use bald_coff::CoffObject;
use bald_coff_index::symbols::Symbols;
use bald_coff_types::Symbol;
use bald_pe_placements::Placements;
use bald_pe_write_plan::{NO_RVA, OutSec, Placement};
use rustc_hash::FxHashSet;

/// Every object's symbols' addresses.
pub struct LocalRvas(Source);

enum Source {
    /// Each object's symbols', recorded by an earlier link.
    Listed(Vec<Vec<u64>>),
    Placed {
        /// Each output section's address.
        outputs: Vec<u64>,
        /// The (object, symbol)s that lost their names to another definition,
        /// and with them their addresses. Hardly any link has some.
        cleared: FxHashSet<(u32, u32)>,
    },
}

impl Default for LocalRvas {
    fn default() -> Self {
        Self::listed(Vec::new())
    }
}

impl LocalRvas {
    pub fn listed(rvas: Vec<Vec<u64>>) -> Self {
        Self(Source::Listed(rvas))
    }
    /// The addresses that sections placed in `outputs` give their symbols.
    pub fn placed(outputs: &[OutSec]) -> Self {
        Self(Source::Placed {
            outputs: outputs.iter().map(|section| section.rva).collect(),
            cleared: FxHashSet::default(),
        })
    }
    /// The symbol has no address of its own from here on.
    pub fn clear(&mut self, object: usize, symbol: usize) {
        match &mut self.0 {
            Source::Listed(rvas) => rvas[object][symbol] = NO_RVA,
            Source::Placed { cleared, .. } => _ = cleared.insert((object as u32, symbol as u32)),
        }
    }
    /// Move each output section, and so the symbols in it, by its shift.
    pub fn shift(&mut self, shifts: &[u64]) {
        match &mut self.0 {
            Source::Listed(_) => unreachable!("recorded addresses are final"),
            Source::Placed { outputs, .. } => {
                for (rva, shift) in outputs.iter_mut().zip(shifts) {
                    *rva += shift;
                }
            }
        }
    }
    /// Those of `object`, the one at `index`, whose sections have `placements`.
    pub fn object<'s>(
        &'s self,
        index: usize,
        object: &'s CoffObject<'_>,
        placements: &'s Placements,
    ) -> Option<Locals<'s>> {
        Some(match &self.0 {
            Source::Listed(rvas) => Locals::Listed(rvas.get(index)?),
            Source::Placed { outputs, cleared } => Locals::Placed {
                symbols: &object.symbols,
                placements,
                outputs,
                cleared: (!cleared.is_empty()).then_some((cleared, index as u32)),
            },
        })
    }
}

/// One object's symbols' addresses.
#[derive(Clone, Copy)]
pub enum Locals<'a> {
    Listed(&'a [u64]),
    Placed {
        symbols: &'a Symbols<'a>,
        placements: &'a Placements,
        outputs: &'a [u64],
        cleared: Option<(&'a FxHashSet<(u32, u32)>, u32)>,
    },
}

impl Locals<'_> {
    pub const NONE: Self = Self::Listed(&[]);

    #[expect(clippy::len_without_is_empty, reason = "a count of symbols for messages, not a collection")]
    pub fn len(&self) -> usize {
        match self {
            Self::Listed(rvas) => rvas.len(),
            Self::Placed { symbols, .. } => symbols.len(),
        }
    }
    /// The address of the symbol at `index`: `NO_RVA` unless a section in the
    /// image defines it, `None` if there is no such symbol.
    #[inline]
    pub fn get(&self, index: usize) -> Option<u64> {
        match *self {
            Self::Listed(rvas) => rvas.get(index).copied(),
            Self::Placed { symbols, placements, .. } => {
                let symbol = symbols.get(index)?;
                let section = usize::try_from(symbol.section_number).ok().and_then(|number| number.checked_sub(1));
                let Some(placement) = section.and_then(|section| placements.get(section)).filter(|p| !p.dropped())
                else {
                    return Some(NO_RVA);
                };
                self.placed(index, &symbol, placement)
            }
        }
    }
    /// The address of `symbol`, the one at `index`, and its section's placement,
    /// if the image keeps that and the symbol has an address of its own.
    /// `placements` are its object's, and looked in once for both.
    #[inline]
    pub fn in_image<'p>(
        &self,
        index: usize,
        symbol: &Symbol,
        placements: &'p Placements,
    ) -> Option<(u64, &'p Placement)> {
        let section = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
        let placement = placements.get(section).filter(|placement| !placement.dropped())?;
        let rva = self.placed(index, symbol, placement).filter(|&rva| rva != NO_RVA)?;
        Some((rva, placement))
    }
    /// As [`Self::get`] for `symbol`, the one at `index`, whose section the
    /// image keeps, at `placement`.
    #[inline]
    fn placed(&self, index: usize, symbol: &Symbol, placement: &Placement) -> Option<u64> {
        match *self {
            Self::Listed(rvas) => rvas.get(index).copied(),
            Self::Placed { outputs, cleared, .. } => {
                if cleared.is_some_and(|(cleared, object)| cleared.contains(&(object, index as u32))) {
                    return Some(NO_RVA);
                }
                Some(outputs[placement.out.index()] + placement.off + value(symbol))
            }
        }
    }
}

/// How far into its section a symbol is.
#[inline]
pub fn value(symbol: &Symbol) -> u64 {
    if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_SECTION { 0 } else { u64::from(symbol.value) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_STATIC};
    use bald_pe_write_plan::Disposition;
    use bald_pe_write_types::OutputSectionId;

    #[test]
    fn addresses_follow_sections_and_can_be_cleared_and_shifted() {
        let mut bytes = vec![0u8; 24];
        bytes[..2].copy_from_slice(&bald_coff_types::IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        let mut object = CoffObject::parse("locals.obj", &bytes).unwrap();
        for (storage_class, section_number, value) in [
            (IMAGE_SYM_CLASS_EXTERNAL, 1, 4),
            (IMAGE_SYM_CLASS_STATIC, 2, 8),
            (IMAGE_SYM_CLASS_STATIC, 3, 0),
            (IMAGE_SYM_CLASS_STATIC, -1, 5),
            (IMAGE_SYM_CLASS_SECTION, 2, 0x6000_0020),
        ] {
            object.symbols.change().push(Symbol { storage_class, section_number, value, ..Symbol::placeholder() });
        }
        let placement = |out, off| Placement { out: OutputSectionId::from_u32(out), off, ..Placement::default() };
        let dropped = Placement { disposition: Disposition::Discarded, ..placement(0, 0) };
        let placements: Placements = [placement(1, 0x10), placement(0, 0x20), dropped].into_iter().collect();
        let output = |rva| OutSec { rva, ..OutSec::unplaced(b".x", 0, 1, 0x100, true) };
        let mut rvas = LocalRvas::placed(&[output(0x1000), output(0x2000)]);
        let all = |rvas: &LocalRvas| {
            let locals = rvas.object(3, &object, &placements).unwrap();
            assert_eq!((locals.len(), locals.get(5)), (5, None));
            [0, 1, 2, 3, 4].map(|index| locals.get(index).unwrap())
        };
        assert_eq!(all(&rvas), [0x2014, 0x1028, NO_RVA, NO_RVA, 0x1020]);
        rvas.shift(&[0, 0x300]);
        rvas.clear(3, 1);
        rvas.clear(2, 0);
        assert_eq!(all(&rvas), [0x2314, NO_RVA, NO_RVA, NO_RVA, 0x1020]);
        let listed = LocalRvas::listed(vec![vec![7, NO_RVA]]);
        let locals = listed.object(0, &object, &placements).unwrap();
        assert_eq!([0, 1, 2].map(|index| locals.get(index)), [Some(7), Some(NO_RVA), None]);
        assert!(listed.object(1, &object, &placements).is_none());
    }
}
