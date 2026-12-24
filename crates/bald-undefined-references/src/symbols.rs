//! The symbols around a reference: an object's symbols sorted by address
//! once, for reports that look up thousands of places in it.
use bald_elf_types::{EM_AARCH64, EM_ARM, EM_RISCV, STB_LOCAL, STT_FILE, STT_FUNC, STT_NOTYPE, STT_SECTION};
use bald_input_types::ObjectFile;

/// A symbol's section, first byte and index, in that order.
type Start = (usize, u64, usize);

const STV_HIDDEN: u8 = 2;

/// Whether an untyped symbol only marks where code (`$x.0`) or data (`$d`)
/// starts, or is a local label of RISC-V (`.Lpcrel_hi0`). Clang lists these
/// after the function at the same address. GNU ld names the local labels
/// that other machines' objects keep.
fn mapping(machine: u16, name: &[u8]) -> bool {
    matches!(machine, EM_AARCH64 | EM_ARM | EM_RISCV)
        && matches!(name, [b'$', b'x' | b'd' | b'a' | b't'] | [b'$', b'x' | b'd' | b'a' | b't', b'.', ..])
        || machine == EM_RISCV && (name.starts_with(b"$x") || name.starts_with(b".L"))
}

pub(crate) struct Symbols {
    /// The first STT_FILE symbol.
    pub(crate) source: Option<usize>,
    /// Sized symbols, each with its end and the furthest end up to here in
    /// its section.
    sized: Vec<(Start, u64, u64)>,
    /// Named functions and untyped symbols.
    functions: Vec<Start>,
}

impl Symbols {
    pub(crate) fn of(object: &ObjectFile<'_>) -> Self {
        let mut found = Self { source: None, sized: Vec::new(), functions: Vec::new() };
        for (index, sym) in object.symbols.iter().enumerate() {
            let kind = sym.sym_type();
            if kind == STT_FILE && found.source.is_none() {
                found.source = Some(index);
            }
            let Some(section) = object.sym_real_section(index) else { continue };
            let start = (section.index(), sym.st_value, index);
            if sym.st_size != 0 && !matches!(kind, STT_SECTION | STT_FILE) {
                found.sized.push((start, sym.st_value.saturating_add(sym.st_size), 0));
            }
            let name = object.sym_name(sym);
            // GNU ld passes over these: LoongArch's assembler makes one
            // (`L0^A`) for each place its relaxation refers to.
            let unnamed = sym.st_size == 0 && sym.binding() == STB_LOCAL && sym.st_other & 3 == STV_HIDDEN;
            let place = kind == STT_NOTYPE && !unnamed && !mapping(object.e_machine, name);
            if !name.is_empty() && (kind == STT_FUNC || place) {
                found.functions.push(start);
            }
        }
        found.finish();
        found
    }

    /// Order the symbols and fill in how far each one's predecessors reach.
    fn finish(&mut self) {
        self.functions.sort_unstable();
        self.sized.sort_unstable();
        let mut furthest = (0, 0);
        for ((section, ..), end, reach) in &mut self.sized {
            furthest = (*section, if furthest.0 == *section { furthest.1.max(*end) } else { *end });
            *reach = furthest.1;
        }
    }

    /// The first symbol in table order whose bytes hold `offset`.
    pub(crate) fn enclosing(&self, section: usize, offset: u64) -> Option<usize> {
        let before = self.sized.partition_point(|&((at, value, _), ..)| (at, value) <= (section, offset));
        (self.sized[..before].iter().rev())
            .take_while(|&&((at, ..), _, reach)| at == section && reach > offset)
            .filter(|&&(_, end, _)| end > offset)
            .map(|&((.., index), ..)| index)
            .min()
    }

    /// The last function at or before `offset`; of several at one address
    /// the last in table order.
    pub(crate) fn preceding(&self, section: usize, offset: u64) -> Option<usize> {
        let before = self.functions.partition_point(|&(at, value, _)| (at, value) <= (section, offset));
        let &(at, _, index) = self.functions.get(before.checked_sub(1)?)?;
        (at == section).then_some(index)
    }
}

#[cfg(test)]
mod tests {
    use super::Symbols;

    #[test]
    fn enclosing_agrees_with_a_scan_of_the_table() {
        let mut seed = 7u64;
        let mut next = |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        for _ in 0..200 {
            let table: Vec<(usize, u64, u64)> =
                (0..next(12)).map(|_| (next(3) as usize, next(20), 1 + next(9))).collect();
            let mut symbols = Symbols { source: None, sized: Vec::new(), functions: Vec::new() };
            for (index, &(section, value, size)) in table.iter().enumerate() {
                symbols.sized.push(((section, value, index), value + size, 0));
                symbols.functions.push((section, value, index));
            }
            symbols.finish();
            for section in 0..4 {
                for offset in 0..32 {
                    let held = |&(at, value, size): &(usize, u64, u64)| {
                        at == section && value <= offset && offset < value + size
                    };
                    assert_eq!(symbols.enclosing(section, offset), table.iter().position(held), "{table:?}");
                    let preceding = (table.iter().enumerate())
                        .filter(|&(_, &(at, value, _))| at == section && value <= offset)
                        .max_by_key(|&(_, &(_, value, _))| value);
                    assert_eq!(symbols.preceding(section, offset), preceding.map(|(index, _)| index), "{table:?}");
                }
            }
        }
    }
}
