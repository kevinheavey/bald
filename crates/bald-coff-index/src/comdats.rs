//! The section definitions of COMDATs, noted as an object's symbols are read.
//!
//! In a C++ object most symbol records are these: a section symbol, its
//! auxiliary record and the leader. Reading them again for the few bytes that
//! COMDAT selection needs took 1.7 GB of memory traffic of a Debug Clang link.

use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_LABEL, IMAGE_SYM_CLASS_STATIC, Symbol};

/// A COMDAT section's definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComdatDefinition {
    /// The section, by index.
    pub section: u32,
    /// The auxiliary record's section number, of an associative section, or
    /// else its checksum.
    pub detail: [u8; 4],
    /// The index of the symbol after the definition, which may be the leader.
    pub next: u32,
    pub selection: u8,
    pub leader: Leader,
}

/// Whether the symbol after a definition is the section's leader.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leader {
    External,
    /// A local symbol: the section is unique to its object.
    Local,
    Elsewhere,
}

/// Associative sections name another in their auxiliary record.
const ASSOCIATIVE: u8 = bald_coff_types::IMAGE_COMDAT_SELECT_ASSOCIATIVE;

/// The [`ComdatDefinition`]s of an object whose symbols are noted in order.
#[derive(Default)]
pub struct Collector(Vec<ComdatDefinition>);

impl Collector {
    /// Note the symbol at `at`, with its first auxiliary record; `comdat`
    /// tells whether a section, by index, is a COMDAT.
    #[inline]
    pub fn note<'r>(
        &mut self,
        at: u32,
        symbol: &Symbol,
        comdat: impl Fn(usize) -> bool,
        aux: impl FnOnce() -> Option<&'r [u8]>,
    ) {
        if symbol.section_number <= 0 {
            return;
        }
        let section = symbol.section_number as u32 - 1;
        if let Some(last) = self.0.last_mut().filter(|last| last.next == at && last.section == section) {
            last.leader = match symbol.storage_class {
                IMAGE_SYM_CLASS_EXTERNAL => Leader::External,
                IMAGE_SYM_CLASS_STATIC | IMAGE_SYM_CLASS_LABEL if symbol.aux_count == 0 => Leader::Local,
                _ => Leader::Elsewhere,
            };
        }
        if symbol.aux_count != 0
            && symbol.storage_class == IMAGE_SYM_CLASS_STATIC
            && symbol.value == 0
            && symbol.sym_type == 0
            && comdat(section as usize)
            && let Some(aux) = aux().filter(|aux| aux.len() >= 18)
        {
            let selection = aux[14];
            let detail = if selection == ASSOCIATIVE {
                // Only bigobj's 20-byte record has a high half (bytes 16 and
                // 17); in an ordinary one those bytes are padding.
                let high = if aux.len() >= 20 { [aux[16], aux[17]] } else { [0, 0] };
                [aux[12], aux[13], high[0], high[1]]
            } else {
                [aux[8], aux[9], aux[10], aux[11]]
            };
            let next = at.saturating_add(1 + u32::from(symbol.aux_count));
            self.0.push(ComdatDefinition { section, detail, next, selection, leader: Leader::Elsewhere });
        }
    }

    pub fn finish(self) -> Box<[ComdatDefinition]> {
        self.0.into()
    }
}

#[cfg(test)]
mod tests {
    use super::{Collector, ComdatDefinition, Leader};
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, Symbol};

    #[test]
    fn a_definition_is_noted_with_what_follows_it() {
        let section = |section_number| Symbol {
            storage_class: IMAGE_SYM_CLASS_STATIC,
            section_number,
            aux_count: 1,
            ..Symbol::placeholder()
        };
        let named = |storage_class, section_number| Symbol { storage_class, section_number, ..Symbol::placeholder() };
        let aux = Symbol::placeholder();
        // An external leader, an associative section, a local leader, a
        // section that is no COMDAT, and one whose leader is elsewhere.
        let symbols = [
            section(1),
            aux,
            named(IMAGE_SYM_CLASS_EXTERNAL, 1),
            section(2),
            aux,
            section(3),
            aux,
            named(IMAGE_SYM_CLASS_STATIC, 3),
            section(4),
            aux,
            section(5),
            aux,
            named(IMAGE_SYM_CLASS_EXTERNAL, 1),
        ];
        let mut record = [0u8; 18];
        record[8..12].copy_from_slice(&[1, 2, 3, 4]);
        record[12] = 1;
        let mut definitions = Collector::default();
        for (at, symbol) in (0u32..).zip(&symbols) {
            record[14] = if symbol.section_number == 2 { 5 } else { 2 };
            definitions.note(at, symbol, |section| section != 3, || Some(&record));
        }
        let expected = [
            (0, [1, 2, 3, 4], 2, 2, Leader::External),
            (1, [1, 0, 0, 0], 5, 5, Leader::Elsewhere),
            (2, [1, 2, 3, 4], 7, 2, Leader::Local),
            (4, [1, 2, 3, 4], 12, 2, Leader::Elsewhere),
        ]
        .map(|(section, detail, next, selection, leader)| ComdatDefinition {
            section,
            detail,
            next,
            selection,
            leader,
        });
        assert_eq!(definitions.finish()[..], expected);
    }
}
