//! Bind one ordinary ELF symbol occurrence: record an undefined reference or
//! select an object-file definition. The shard handles diagnostic policy and
//! formatting after a collision, while retaining the original winner.
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_input_types::{FileId, InputSymbolId};
use bald_resolve_shard_state::ShardGlobalId;
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};
use bald_resolve_types::{
    Definition, Global, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, TLS_PLAIN_REFERENCE,
    TLS_REFERENCE, UniqueState,
};

/// Positional evidence retained when selecting an object-file winner.
/// Only a weak section definition has a defining input file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Displaced {
    Demand(FileId),
    WeakDefinition(FileId),
    CommonDefinition,
}
impl Displaced {
    #[inline]
    pub fn previous(g: &Global<'_>) -> Option<Self> {
        match g.rank {
            RANK_UNDEF => match g.strong_ref() {
                Some(StrongReference::File(file)) => Some(Self::Demand(file)),
                _ => None,
            },
            RANK_WEAK => g.def.section().map(|symbol| Self::WeakDefinition(symbol.file)),
            RANK_COMMON => Some(Self::CommonDefinition),
            _ => None,
        }
    }
}

/// Tentative definitions accumulate two independent maxima. The first
/// definition starts from (0, 0), before ELF alignment normalization.
#[inline(always)]
fn merge_common(previous: (u64, u64), size: u64, alignment: u64) -> (u64, u64) {
    (previous.0.max(size), previous.1.max(Pow2Alignment::round_up_saturating(alignment).get()))
}

/// Update one tentative definition. Return true only on installation,
/// when the shard must clear a cached section from an earlier winner.
#[inline(always)]
pub fn select_common(
    g: &mut Global<'_>,
    size: u64,
    alignment: u64,
    kind: u8,
    displaced: impl FnOnce(Displaced),
) -> bool {
    match g.rank {
        RANK_STRONG => false,
        RANK_WEAK if g.unique == UniqueState::SELECTED => false,
        RANK_COMMON => {
            if let Definition::Common { size: old_size, align: old_align } = &mut g.def {
                (*old_size, *old_align) = merge_common((*old_size, *old_align), size, alignment);
            }
            false
        }
        _ => {
            if let Some(event) = Displaced::previous(g) {
                displaced(event);
            }
            let (size, align) = merge_common((0, 0), size, alignment);
            g.def = Definition::Common { size, align };
            g.set_unresolved_type(kind);
            g.rank = RANK_COMMON;
            true
        }
    }
}

/// Fold one tentative definition into a shard. Only the first installation
/// can displace an earlier provider and clear its cached section.
#[inline(always)]
pub fn select_common_with_sections(
    g: &mut Global<'_>,
    size: u64,
    alignment: u64,
    symbol_type: u8,
    sections: &mut [u32],
    index: usize,
    displaced: impl FnOnce(Displaced),
) {
    if select_common(g, size, alignment, symbol_type, displaced)
        && let Some(slot) = sections.get_mut(index)
    {
        *slot = 0;
    }
}

pub struct Collision {
    pub previous_unique: bool,
}

/// The definition-selection options that affect a binding.
#[derive(Clone, Copy)]
pub struct DefinitionPolicy {
    pub lld_duplicates: bool,
    pub allow_multiple_def: bool,
}

// The per-symbol loop needs this inlined across the crate boundary.
#[inline(always)]
pub fn select(
    g: &mut Global<'_>,
    source: InputSymbolId,
    binding: u8,
    policy: DefinitionPolicy,
    extracted: bool,
    loaded_before: impl Fn(InputSymbolId) -> bool,
    displaced: impl FnOnce(Displaced),
) -> Option<Collision> {
    let lld_duplicates = policy.lld_duplicates;
    let allow_multiple_def = policy.allow_multiple_def;
    let weak = binding == STB_WEAK;
    let unique = lld_duplicates && binding == bald_elf_types::STB_GNU_UNIQUE;
    if g.rank == RANK_UNDEF {
        if let Some(event) = Displaced::previous(g) {
            displaced(event);
        }
        g.def = Definition::Section(source);
        g.unique = if unique { UniqueState::SELECTED } else { UniqueState::NONE };
        g.rank = if weak || unique { RANK_WEAK } else { RANK_STRONG };
        return None;
    }
    // An ordinary UNIQUE loses to the selected WEAK in arrival order.
    // Only extracted archive members can reverse that weak ordering.
    if unique
        && g.rank == RANK_WEAK
        && g.unique != UniqueState::SELECTED
        && !extracted
        && !matches!(g.def, Definition::Section(previous) if loaded_before(previous))
    {
        if g.unique == UniqueState::NONE {
            g.unique = UniqueState::lost(source.file.index());
        }
        return None;
    }
    let rank = if weak || unique { RANK_WEAK } else { RANK_STRONG };
    let previous_unique = (unique || (lld_duplicates && rank == RANK_STRONG))
        && matches!(g.rank, RANK_WEAK | RANK_COMMON)
        && (g.unique == UniqueState::SELECTED || (g.unique.is_lost() && !(unique && g.rank == RANK_WEAK)));
    let unique_collision = (unique && g.rank == RANK_STRONG) || previous_unique;
    let repeated = rank == RANK_STRONG && g.rank == RANK_STRONG && !allow_multiple_def;
    if repeated || unique_collision && !(allow_multiple_def && (rank > g.rank || (unique && g.rank == RANK_COMMON))) {
        return (!allow_multiple_def).then_some(Collision { previous_unique });
    }
    // Of several weak definitions, or strong ones that may repeat, linkers
    // keep the one that they load first. Its archive can come behind that of
    // the other one.
    let earlier = rank == g.rank && matches!(g.def, Definition::Section(previous) if loaded_before(previous));
    if unique && g.rank == RANK_WEAK && !earlier && g.unique == UniqueState::NONE {
        g.unique = UniqueState::lost(source.file.index());
    }
    // UNIQUE ties WEAK in arrival order but outranks COMMON.
    // A scalar rank cannot express both relations.
    if rank > g.rank || earlier || (unique && g.rank == RANK_COMMON) {
        let lost_unique = if g.unique == UniqueState::SELECTED {
            // Only a section definition is ever selected as unique.
            UniqueState::lost(g.def.section().unwrap().file.index())
        } else {
            g.unique
        };
        if let Some(event) = Displaced::previous(g) {
            displaced(event);
        }
        g.def = Definition::Section(source);
        g.rank = rank;
        g.unique = if unique {
            UniqueState::SELECTED
        } else if rank == RANK_WEAK {
            lost_unique
        } else {
            UniqueState::NONE
        };
    }
    None
}

// The per-symbol loop needs this inlined; plain #[inline] left a call (w6 +0.33%).
#[inline(always)]
pub fn observe_reference(
    lld: bool,
    undefined_types: &mut UndefinedTypes,
    index: ShardGlobalId,
    global: &mut Global<'_>,
    declaration: Declaration,
    tls_touched: &mut Vec<u32>,
) {
    // Visibility and variant conventions were merged by the caller.
    // Another plain NOTYPE reference cannot refine this state.
    if declaration.symbol_type == STT_NOTYPE && global.strong_ref().is_some() && global.tls & TLS_PLAIN_REFERENCE != 0 {
        return;
    }
    if declaration.symbol_type == STT_TLS {
        global.tls |= TLS_REFERENCE;
        tls_touched.push(index.get());
    } else {
        global.tls |= TLS_PLAIN_REFERENCE;
    }
    undefined_types.observe(lld, index, global, declaration);
}

#[test]
fn positional_history_carries_the_displaced_file() {
    let mut winner = Global::undefined(b"x");
    let policy = DefinitionPolicy { lld_duplicates: true, allow_multiple_def: false };
    let weak = InputSymbolId::from_usize_unchecked(2, 1);
    let strong = InputSymbolId::from_usize_unchecked(4, 1);
    let mut events = Vec::new();
    winner.set_strong_ref(Some(StrongReference::File(strong.file)));
    for (source, binding) in [(weak, STB_WEAK), (strong, bald_elf_types::STB_GLOBAL)] {
        assert!(select(&mut winner, source, binding, policy, false, |_| false, |e| events.push(e)).is_none());
    }
    assert_eq!(events, [Displaced::Demand(strong.file), Displaced::WeakDefinition(weak.file)]);
    assert_eq!(winner.def.section(), Some(strong));
    winner.rank = RANK_COMMON;
    winner.def = Definition::Common { size: 8, align: 8 };
    assert_eq!(Displaced::previous(&winner), Some(Displaced::CommonDefinition));
}

#[test]
fn tentative_definitions_share_storage_until_a_real_definition_arrives() {
    use bald_elf_types::{STB_GLOBAL, STT_OBJECT};
    let mut winner = Global::undefined(b"count");
    let policy = DefinitionPolicy { lld_duplicates: true, allow_multiple_def: false };
    let weak = InputSymbolId::from_usize_unchecked(2, 1);
    let strong = InputSymbolId::from_usize_unchecked(5, 1);
    let mut events = Vec::new();
    let mut sections = [11, 12, 13];
    winner.hide_archive();
    let visibility = winner.archive_visibility();
    assert!(select(&mut winner, weak, STB_WEAK, policy, false, |_| false, |e| events.push(e)).is_none());
    select_common_with_sections(&mut winner, 24, 3, STT_OBJECT, &mut sections, 1, |e| events.push(e));
    assert!(matches!(winner.def, Definition::Common { size: 24, align: 4 }));
    assert_eq!(winner.rank, RANK_COMMON);
    assert_eq!(winner.archive_visibility(), visibility);
    assert_eq!(winner.unresolved_type(), STT_OBJECT);
    assert_eq!(sections, [11, 0, 13]);

    select_common_with_sections(&mut winner, 12, 16, STT_OBJECT, &mut sections, 0, |e| events.push(e));
    assert!(select(&mut winner, weak, STB_WEAK, policy, false, |_| false, |e| events.push(e)).is_none());
    assert!(matches!(winner.def, Definition::Common { size: 24, align: 16 }));
    assert!(select(&mut winner, strong, STB_GLOBAL, policy, false, |_| false, |e| events.push(e)).is_none());
    select_common_with_sections(&mut winner, 32, 32, STT_OBJECT, &mut sections, 2, |e| events.push(e));
    assert_eq!(winner.rank, RANK_STRONG);
    assert_eq!(winner.def.section(), Some(strong));
    assert_eq!(events, [Displaced::WeakDefinition(weak.file), Displaced::CommonDefinition]);
    assert_eq!(sections, [11, 0, 13]);
}

#[test]
fn common_without_a_section_cache_displaces_only_a_real_demand() {
    let mut winner = Global::undefined(b"array");
    let file = FileId::from_u32(3);
    winner.set_strong_ref(Some(StrongReference::File(file)));
    let mut events = Vec::new();
    select_common_with_sections(&mut winner, 8, u64::MAX, STT_NOTYPE, &mut [], 4, |e| events.push(e));
    assert_eq!(events, [Displaced::Demand(file)]);
    assert!(matches!(winner.def, Definition::Common { size: 8, align } if align == 1 << 63));
    winner.rank = RANK_WEAK;
    winner.unique = UniqueState::SELECTED;
    let selected = InputSymbolId::from_usize_unchecked(3, 2);
    winner.def = Definition::Section(selected);
    select_common_with_sections(&mut winner, 9, 8, STT_NOTYPE, &mut [], 4, |e| events.push(e));
    assert_eq!(winner.def.section(), Some(selected));
    assert_eq!(events, [Displaced::Demand(file)]);
}

#[cfg(test)]
mod common_tests {
    use super::{DefinitionPolicy, Displaced, merge_common, select, select_common};
    use bald_elf_types::{STB_GLOBAL, STB_GNU_UNIQUE, STB_WEAK, STT_OBJECT};
    use bald_input_types::InputSymbolId;
    use bald_resolve_types::{Definition, Global, RANK_COMMON, RANK_STRONG, StrongReference};

    const STRICT: DefinitionPolicy = DefinitionPolicy { lld_duplicates: true, allow_multiple_def: false };

    #[test]
    fn common_displaces_weak_once_and_loses_to_strong() {
        let weak = InputSymbolId::from_usize_unchecked(1, 3);
        let strong = InputSymbolId::from_usize_unchecked(2, 4);
        let mut g = Global::undefined(b"storage");
        g.undef_type = 0xa0;
        assert!(select(&mut g, weak, STB_WEAK, STRICT, false, |_| false, |_| unreachable!()).is_none());
        let mut events = Vec::new();
        assert!(select_common(&mut g, 31, 8, STT_OBJECT, |d| events.push(d)));
        assert_eq!((g.rank, g.undef_type), (RANK_COMMON, 0xa1));
        assert!(!select_common(&mut g, 7, 64, STT_OBJECT, |d| events.push(d)));
        assert!(select(&mut g, weak, STB_WEAK, STRICT, false, |_| false, |d| events.push(d)).is_none());
        assert!(matches!(g.def, Definition::Common { size: 31, align: 64 }));
        assert!(select(&mut g, strong, STB_GLOBAL, STRICT, false, |_| false, |d| events.push(d)).is_none());
        assert!(!select_common(&mut g, 47, 128, STT_OBJECT, |d| events.push(d)));
        assert_eq!(events, [Displaced::WeakDefinition(weak.file), Displaced::CommonDefinition]);
        assert_eq!((g.rank, g.def.section()), (RANK_STRONG, Some(strong)));
    }

    #[test]
    fn common_discharges_a_demand_but_preserves_selected_unique() {
        let sym = InputSymbolId::from_usize_unchecked(3, 2);
        let mut g = Global::undefined(b"storage");
        g.set_strong_ref(Some(StrongReference::File(sym.file)));
        let mut event = None;
        assert!(select_common(&mut g, 7, 1, STT_OBJECT, |d| event = Some(d)));
        assert_eq!(event, Some(Displaced::Demand(sym.file)));
        let mut unique = Global::undefined(b"unique");
        assert!(select(&mut unique, sym, STB_GNU_UNIQUE, STRICT, false, |_| false, |_| unreachable!()).is_none());
        assert!(!select_common(&mut unique, 19, 16, STT_OBJECT, |_| unreachable!()));
        assert_eq!(unique.def.section(), Some(sym));
    }

    #[test]
    fn common_keeps_both_maxima_in_either_order() {
        let large = merge_common((0, 0), 55, 0);
        let aligned = merge_common((0, 0), 3, 9);
        assert_eq!(large, (55, 1));
        assert_eq!(aligned, (3, 16));
        assert_eq!(merge_common(large, 3, 9), (55, 16));
        assert_eq!(merge_common(aligned, 55, 0), (55, 16));
        assert_eq!(merge_common((55, 16), 1, 8), (55, 16));
    }

    #[test]
    fn common_saturates_the_alignment_only() {
        assert_eq!(merge_common((0, 0), u64::MAX, u64::MAX), (u64::MAX, 1 << 63));
    }
}
