//! The symbols around a reference: an object's symbols sorted by address
//! once, for reports that look up thousands of places in it.
use bald_elf_types::{EM_AARCH64, EM_ARM, EM_RISCV, STB_LOCAL, STT_FILE, STT_FUNC, STT_NOTYPE, STT_SECTION};
use bald_input_types::ObjectFile;
use std::cell::Cell;

/// A symbol's section, first byte and index, in that order.
type Start = (usize, u64, usize);

/// A function, or an untyped symbol that may be one.
#[derive(Clone, Copy)]
struct Function {
    start: Start,
    /// Where it ends: without a size, after one byte.
    end: u64,
    typed: bool,
}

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
    functions: Vec<Function>,
    /// The functions among them. Labels in one can be many.
    typed: Vec<Function>,
    /// The last answer of [`Self::preceding`], its end cut at a later symbol.
    last: Cell<Option<Function>>,
}

impl Symbols {
    pub(crate) fn of(object: &ObjectFile<'_>) -> Self {
        let mut found =
            Self { source: None, sized: Vec::new(), functions: Vec::new(), typed: Vec::new(), last: Cell::new(None) };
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
                let end = sym.st_value.saturating_add(sym.st_size.max(1));
                found.functions.push(Function { start, end, typed: kind == STT_FUNC });
            }
        }
        found.finish();
        found
    }

    /// Order the symbols and fill in how far each one's predecessors reach.
    fn finish(&mut self) {
        self.functions.sort_unstable_by_key(|function| function.start);
        self.typed = self.functions.iter().filter(|function| function.typed).copied().collect();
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

    /// The function whose bytes hold `offset`, the first in table order of
    /// several at one address. Labels may lie between; functions do not nest.
    pub(crate) fn function(&self, section: usize, offset: u64) -> Option<usize> {
        let before = self.typed.partition_point(|f| (f.start.0, f.start.1) <= (section, offset));
        let mut functions = self.typed[..before].iter().rev().take_while(|f| f.start.0 == section).peekable();
        let value = functions.peek()?.start.1;
        functions.take_while(|f| f.start.1 == value).filter(|f| f.end > offset).map(|f| f.start.2).last()
    }

    /// The function or untyped symbol that bfd names for `offset` without
    /// line tables (`_bfd_elf_find_function`): the last answer while its
    /// bytes hold `offset`, or else the closest one at or before it.
    pub(crate) fn preceding(&self, section: usize, offset: u64) -> Option<usize> {
        if let Some(last) = self.last.get()
            && last.start.0 == section
            && (last.start.1..last.end).contains(&offset)
        {
            return Some(last.start.2);
        }
        self.last.set(None);
        let before = self.functions.partition_point(|f| (f.start.0, f.start.1) <= (section, offset));
        let (closest, after) = self.functions.split_at(before);
        let &Function { start: (at, value, _), .. } = closest.last().filter(|f| f.start.0 == section)?;
        // A symbol listed later that starts in the found one's bytes ends it.
        let cut = |found: Function, until: usize| {
            let mut inside = after.iter().take_while(|f| f.start.0 == section && f.start.1 < found.end);
            let next = inside.find(|f| (found.start.2..until).contains(&f.start.2));
            Function { end: next.map_or(found.end, |next| next.start.1), ..found }
        };
        let first = closest.partition_point(|f| (f.start.0, f.start.1) < (at, value));
        let mut found = closest[first];
        for &next in &closest[first + 1..] {
            // One that holds `offset` goes before one that does not, a
            // function before an untyped symbol, and then the smaller.
            let better = if found.end <= offset {
                next.end > found.end
            } else if next.end <= offset {
                false
            } else if next.typed != found.typed {
                next.typed
            } else {
                next.end < cut(found, next.start.2).end
            };
            if better {
                found = next;
            }
        }
        self.last.set(Some(cut(found, usize::MAX)));
        Some(found.start.2)
    }
}

#[cfg(test)]
mod tests {
    use super::{Function, Symbols};
    use std::cell::Cell;

    fn empty() -> Symbols {
        Symbols { source: None, sized: Vec::new(), functions: Vec::new(), typed: Vec::new(), last: Cell::new(None) }
    }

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
            let mut symbols = empty();
            for (index, &(section, value, size)) in table.iter().enumerate() {
                symbols.sized.push(((section, value, index), value + size, 0));
            }
            symbols.finish();
            for section in 0..4 {
                for offset in 0..32 {
                    let held = |&(at, value, size): &(usize, u64, u64)| {
                        at == section && value <= offset && offset < value + size
                    };
                    assert_eq!(symbols.enclosing(section, offset), table.iter().position(held), "{table:?}");
                }
            }
        }
    }

    /// bfd's `_bfd_elf_find_function` and `better_fit`, with its cache.
    #[derive(Default)]
    struct Bfd {
        section: usize,
        /// Index, value and size.
        found: Option<(usize, u64, u64)>,
    }

    impl Bfd {
        fn find(&mut self, table: &[(usize, u64, u64, bool)], section: usize, offset: u64) -> Option<usize> {
            if let Some((index, value, size)) = self.found
                && self.section == section
                && (value..value + size).contains(&offset)
            {
                return Some(index);
            }
            (self.section, self.found) = (section, None);
            for (index, &(at, value, size, typed)) in table.iter().enumerate() {
                if at != section {
                    continue;
                }
                let size = size.max(1);
                let better = value <= offset
                    && self.found.is_none_or(|(old, best, reach)| {
                        if value != best {
                            value > best
                        } else if best + reach <= offset {
                            size > reach
                        } else if value + size <= offset {
                            false
                        } else if table[old].3 != typed {
                            typed
                        } else {
                            size < reach
                        }
                    });
                if better {
                    self.found = Some((index, value, size));
                } else if let Some((_, best, reach)) = &mut self.found
                    && value > offset
                    && value < *best + *reach
                {
                    *reach = value - *best;
                }
            }
            self.found.map(|(index, ..)| index)
        }
    }

    #[test]
    fn preceding_agrees_with_bfd() {
        let mut seed = 11u64;
        let mut next = |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        for _ in 0..2000 {
            let table: Vec<(usize, u64, u64, bool)> =
                (0..next(12)).map(|_| (next(2) as usize, next(20), next(9), next(2) == 0)).collect();
            let mut symbols = empty();
            for (index, &(section, value, size, typed)) in table.iter().enumerate() {
                symbols.functions.push(Function { start: (section, value, index), end: value + size.max(1), typed });
            }
            symbols.finish();
            let mut bfd = Bfd::default();
            for _ in 0..40 {
                let (section, offset) = (next(3) as usize, next(32));
                assert_eq!(symbols.preceding(section, offset), bfd.find(&table, section, offset), "{table:?}");
            }
        }
    }

    #[test]
    fn a_function_is_found_behind_many_labels() {
        const LABELS: usize = 400_000;
        let function = |value: usize, typed: bool, size: u64| Function {
            start: (0, value as u64, value),
            end: value as u64 + size,
            typed,
        };
        let mut symbols = empty();
        symbols.functions.push(function(0, true, LABELS as u64));
        symbols.functions.extend((1..LABELS).map(|value| function(value, false, 1)));
        symbols.finish();
        // Each search walked over all labels in between, which took a minute.
        let start = std::time::Instant::now();
        assert!((0..LABELS as u64).all(|offset| symbols.function(0, offset) == Some(0)));
        assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
        assert_eq!(symbols.function(0, LABELS as u64), None);
    }
}
