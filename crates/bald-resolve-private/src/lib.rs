//! Private definitions (clanker-docs/middle-end-redesign.md, "Plan: private
//! definitions"): a global symbol row whose name occurs once in the whole
//! link, as a definition, and that nothing looks up by name. Resolution gives
//! it no `Global`: its file slot holds [`PRIVATE`] instead of a `GlobalId`,
//! and every consumer treats it as a local of its file, though the output
//! `.symtab` still lists it as a global. Slots are read through [`public`]
//! (or [`row_global`]), so no site indexes the global table with the mark;
//! one that did would index past the end of any table and panic.
use bald_elf_types::{SHF_EXCLUDE, SHF_TLS, STB_GLOBAL, STB_WEAK, STT_GNU_IFUNC, STT_TLS};
use bald_input_types::{FileRef, GlobalId};
use rustc_hash::FxHashSet;

/// A private row's file slot. No global table reaches this index, and a
/// keyed name's phase-1 slot is rewritten before resolution ends.
pub const PRIVATE: GlobalId = GlobalId::from_u32(u32::MAX);

/// The global a file slot names: `None` for a private row.
#[inline(always)]
pub fn public(slot: GlobalId) -> Option<GlobalId> {
    if slot == PRIVATE { None } else { Some(slot) }
}

/// Whether a file slot marks a private row.
#[inline(always)]
pub fn is_private(slot: GlobalId) -> bool {
    slot == PRIVATE
}

/// The global symbol `symbol` of a file names, given the file's slots and
/// first global: `None` for a local, a private row or an index past the end.
#[inline(always)]
pub fn row_global(slots: &[GlobalId], first_global: usize, symbol: usize) -> Option<GlobalId> {
    public(*slots.get(symbol.checked_sub(first_global)?)?)
}

/// Whether row `symbol` of a file is private, given its slots.
#[inline(always)]
pub fn row_private(slots: &[GlobalId], first_global: usize, symbol: usize) -> bool {
    symbol.checked_sub(first_global).and_then(|row| slots.get(row)).is_some_and(|&slot| is_private(slot))
}

/// The names a link still looks up after resolution, which stay globals:
/// the entry and the `-u` / `--require-defined` roots. Reserved spellings
/// ([`reserved`]) are excluded on their own.
pub struct Policy {
    roots: FxHashSet<Vec<u8>>,
}

impl Policy {
    pub fn new<'a>(roots: impl IntoIterator<Item = &'a [u8]>) -> Self {
        Self { roots: roots.into_iter().map(<[u8]>::to_vec).collect() }
    }

    /// Whether the one occurrence of `name`, row `symbol` of `file`, can be
    /// private: an ordinary definition in a kept, non-TLS section.
    /// `discarded` is the file's COMDAT discard mask.
    pub fn eligible(&self, file: &FileRef<'_>, symbol: usize, discarded: Option<&[bool]>, name: &[u8]) -> bool {
        let Some(sym) = file.symbols.get(symbol) else { return false };
        if sym.is_undef() || sym.is_common() || sym.is_abs() || !matches!(sym.binding(), STB_GLOBAL | STB_WEAK) {
            return false;
        }
        if matches!(sym.sym_type(), STT_TLS | STT_GNU_IFUNC) {
            return false;
        }
        let Some(section) = file.sym_real_section(symbol) else { return false };
        if discarded.is_some_and(|mask| mask.get(section.index()).is_none_or(|&dropped| dropped)) {
            return false;
        }
        let Some(header) = file.sections.get(section.index()) else { return false };
        header.sh_flags & (SHF_EXCLUDE | SHF_TLS) == 0 && !reserved(name) && !self.roots.contains(name)
    }
}

/// Spellings the linker defines, finds or rewrites by name: reserved
/// identifiers (`_` and an upper-case letter or `_`, except mangled C++
/// `_Z` and Rust `_R` names), dotted names, versioned names and GNU's
/// unprefixed image bounds.
pub fn reserved(name: &[u8]) -> bool {
    let reserved_prefix = match name {
        [] | [b'.', ..] => true,
        [b'_', b'Z' | b'R', ..] => false,
        [b'_', ..] => true,
        _ => false,
    };
    reserved_prefix || name.contains(&b'@') || matches!(name, b"end" | b"etext" | b"edata")
}

/// Renumbered value of a private name: it has no number.
pub const NO_NUMBER: u32 = u32::MAX;

/// One shard's unkeyed names while numbering: each name's occurrence count
/// (saturating) and first occurrence, by first-occurrence number.
#[derive(Default)]
pub struct Census {
    first: Vec<(u32, u32)>,
    count: Vec<u8>,
}

impl Census {
    pub fn with_capacity(names: usize) -> Self {
        Self { first: Vec::with_capacity(names), count: Vec::with_capacity(names) }
    }

    /// An occurrence of the name numbered `number`, row `symbol` of `file`.
    /// Names are numbered in the order they first occur.
    #[inline]
    pub fn occur(&mut self, number: usize, file: usize, symbol: u32) {
        match self.count.get_mut(number) {
            Some(count) => *count = count.saturating_add(1),
            None => {
                debug_assert_eq!(number, self.count.len());
                self.first.push((file as u32, symbol));
                self.count.push(1);
            }
        }
    }

    /// Dense numbers for the names that stay global, in their order, and
    /// [`NO_NUMBER`] for the names that occur once at a row `private`
    /// accepts (file, symbol); with how many are private.
    pub fn renumber(self, private: impl Fn(usize, usize) -> bool) -> (Vec<u32>, u32) {
        let mut next = 0u32;
        let numbers = (self.count.iter().zip(&self.first))
            .map(|(&count, &(file, symbol))| {
                if count == 1 && private(file as usize, symbol as usize) {
                    NO_NUMBER
                } else {
                    next += 1;
                    next - 1
                }
            })
            .collect();
        (numbers, self.count.len() as u32 - next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserved_spellings() {
        for name in [&b"_end"[..], b"__start_foo", b"_GLOBAL_OFFSET_TABLE_", b".TOC.", b"end", b"f@V1", b""] {
            assert!(reserved(name), "{}", String::from_utf8_lossy(name));
        }
        for name in [&b"_ZN3foo3barEv"[..], b"_RNvCs1_5crate3foo", b"main", b"helper_1"] {
            assert!(!reserved(name), "{}", String::from_utf8_lossy(name));
        }
    }

    #[test]
    fn census_renumbers_densely() {
        let mut census = Census::default();
        // Names 0 and 2 occur once; 1 twice.
        census.occur(0, 0, 5);
        census.occur(1, 0, 6);
        census.occur(1, 1, 7);
        census.occur(2, 1, 8);
        let (numbers, privates) = census.renumber(|file, symbol| (file, symbol) != (1, 8));
        assert_eq!(numbers, [NO_NUMBER, 0, 1]);
        assert_eq!(privates, 1);
        assert_eq!(PRIVATE.get(), u32::MAX);
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 3), None);
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 2), Some(GlobalId::from_u32(3)));
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 1), None);
    }
}
