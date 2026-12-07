//! Private definitions (clanker-docs/middle-end-redesign.md, "Plan: private
//! definitions"): a global symbol row whose name occurs once in the whole
//! link, as a definition, and that nothing looks up by name. Resolution gives
//! it no `Global`: its file slot holds [`PRIVATE`] instead of a `GlobalId`,
//! and every consumer treats it as a local of its file, though the output
//! `.symtab` still lists it as a global. Slots are read through [`public`]
//! (or [`row_global`]), so no site indexes the global table with the mark;
//! one that did would index past the end of any table and panic.
use bald_elf_types::{SHF_EXCLUDE, SHF_GROUP, SHF_TLS, STB_GLOBAL, STB_WEAK, STT_GNU_IFUNC, STT_TLS};
use bald_input_types::{FileRef, GlobalId};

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
    /// Few: compared by length first, so nearly no name is read in full.
    roots: Vec<Vec<u8>>,
}

impl Policy {
    pub fn new<'a>(roots: impl IntoIterator<Item = &'a [u8]>) -> Self {
        let mut roots: Vec<Vec<u8>> = roots.into_iter().map(<[u8]>::to_vec).collect();
        roots.sort_unstable();
        roots.dedup();
        Self { roots }
    }

    /// The roots' (confirm hash, length), to compare with an occurrence's.
    pub fn root_identities(&self, keys: &bald_input_name::NameHashKeys) -> rustc_hash::FxHashSet<(u64, u32)> {
        self.roots.iter().map(|root| (bald_input_name::name_confirm(keys, root), root.len() as u32)).collect()
    }
}

/// Spellings the linker defines, finds or rewrites by name: reserved
/// identifiers (`_` and an upper-case letter or `_`, except mangled C++
/// `_Z` and Rust `_R` names), dotted names and GNU's unprefixed image
/// bounds. Versioned names never reach here: links with versioned inputs
/// have no private definitions (`bald-elf-private-gate`).
pub fn reserved(name: &[u8]) -> bool {
    let reserved_prefix = match name {
        [] | [b'.', ..] => true,
        [b'_', b'Z' | b'R', ..] => false,
        [b'_', ..] => true,
        _ => false,
    };
    reserved_prefix || matches!(name, b"end" | b"etext" | b"edata")
}

/// Renumbered value of a private name: it has no number.
pub const NO_NUMBER: u32 = u32::MAX;

/// One shard's unkeyed names while numbering: each name's occurrence count
/// (saturating) and first occurrence, by first-occurrence number.
#[derive(Default)]
pub struct Census {
    /// Whether each name's first occurrence could be private (`candidate`).
    candidate: Vec<bool>,
    count: Vec<u8>,
}

impl Census {
    pub fn with_capacity(names: usize) -> Self {
        Self { candidate: Vec::with_capacity(names), count: Vec::with_capacity(names) }
    }

    /// An occurrence of the name numbered `number`, which could be private
    /// (`candidate`). Names are numbered in the order they first occur.
    #[inline]
    pub fn occur(&mut self, number: usize, candidate: bool) {
        match self.count.get_mut(number) {
            Some(count) => *count = count.saturating_add(1),
            None => {
                debug_assert_eq!(number, self.count.len());
                self.candidate.push(candidate);
                self.count.push(1);
            }
        }
    }

    /// Dense numbers for the names that stay global, in their order, and
    /// [`NO_NUMBER`] for the names that occur once, at a candidate; with how
    /// many are private.
    pub fn renumber(self) -> (Vec<u32>, u32) {
        let mut next = 0u32;
        let numbers = (self.count.iter().zip(&self.candidate))
            .map(|(&count, &candidate)| {
                if count == 1 && candidate {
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

/// Whether global row `symbol` of `file`, with metadata `meta`, could be a
/// private definition: an ordinary GLOBAL or WEAK, non-TLS, non-IFUNC
/// definition with a plain name, in a kept section outside any group (only
/// group members are discarded) and not SHF_EXCLUDE or SHF_TLS.
#[inline]
pub fn candidate(file: &FileRef<'_>, symbol: usize, meta: &bald_input_types::GsymMeta) -> bool {
    use bald_input_types::GsymMeta;
    // Bit 20: a definition in an ordinary section (`GsymMeta::replace_flags`).
    if meta.flags & GsymMeta::PLAIN_NAME == 0 || meta.flags & (1 << 20) == 0 {
        return false;
    }
    let Some(sym) = file.symbols.get(symbol) else { return false };
    if sym.is_common() || sym.is_abs() || !matches!(sym.binding(), STB_GLOBAL | STB_WEAK) {
        return false;
    }
    if matches!(sym.sym_type(), STT_TLS | STT_GNU_IFUNC) {
        return false;
    }
    let Some(section) = file.sym_real_section(symbol) else { return false };
    file.sections
        .get(section.index())
        .is_some_and(|header| header.sh_flags & (SHF_EXCLUDE | SHF_TLS | SHF_GROUP) == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn census_renumbers_densely() {
        let mut census = Census::default();
        // Names 0 and 2 occur once, 1 twice; name 2's row is no candidate.
        census.occur(0, true);
        census.occur(1, true);
        census.occur(1, true);
        census.occur(2, false);
        let (numbers, privates) = census.renumber();
        assert_eq!(numbers, [NO_NUMBER, 0, 1]);
        assert_eq!(privates, 1);
        assert_eq!(PRIVATE.get(), u32::MAX);
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 3), None);
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 2), Some(GlobalId::from_u32(3)));
        assert_eq!(row_global(&[GlobalId::from_u32(3), PRIVATE], 2, 1), None);
    }
}
