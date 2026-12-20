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

#[cfg(kani)]
mod binding_proofs;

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

pub struct Collision {
    pub previous_unique: bool,
}

/// The definition-selection options that affect a binding.
#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct DefinitionPolicy {
    pub lld_duplicates: bool,
    pub allow_multiple_def: bool,
}

/// Fold one tentative definition into its global binding. Only a new
/// COMMON selection displaces the old provider and clears its section.
#[inline(always)]
pub fn select_common(
    g: &mut Global<'_>,
    size: u64,
    alignment: u64,
    symbol_type: u8,
    sections: &mut [u32],
    index: usize,
    displaced: impl FnOnce(Displaced),
) {
    match g.rank {
        RANK_STRONG => {}
        RANK_WEAK if g.unique == UniqueState::SELECTED => {}
        RANK_COMMON => {
            if let Definition::Common { size: old_size, align } = &mut g.def {
                *old_size = (*old_size).max(size);
                *align = (*align).max(Pow2Alignment::round_up_saturating(alignment).get());
            }
        }
        _ => {
            if let Some(event) = Displaced::previous(g) {
                displaced(event);
            }
            g.def = Definition::Common { size, align: Pow2Alignment::round_up_saturating(alignment).get() };
            if let Some(slot) = sections.get_mut(index) {
                *slot = 0;
            }
            g.set_unresolved_type(symbol_type);
            g.rank = RANK_COMMON;
        }
    }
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
    if (rank == RANK_STRONG && g.rank == RANK_STRONG || unique_collision)
        && !(allow_multiple_def && unique_collision && (rank > g.rank || (unique && g.rank == RANK_COMMON)))
    {
        return (!allow_multiple_def).then_some(Collision { previous_unique });
    }
    let earlier_weak = rank == RANK_WEAK
        && g.rank == RANK_WEAK
        && matches!(g.def, Definition::Section(previous) if loaded_before(previous));
    if unique && g.rank == RANK_WEAK && !earlier_weak && g.unique == UniqueState::NONE {
        g.unique = UniqueState::lost(source.file.index());
    }
    // UNIQUE ties WEAK in arrival order but outranks COMMON.
    // A scalar rank cannot express both relations.
    if rank > g.rank || earlier_weak || (unique && g.rank == RANK_COMMON) {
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
    select_common(&mut winner, 24, 3, STT_OBJECT, &mut sections, 1, |e| events.push(e));
    assert!(matches!(winner.def, Definition::Common { size: 24, align: 4 }));
    assert_eq!(winner.rank, RANK_COMMON);
    assert_eq!(winner.archive_visibility(), visibility);
    assert_eq!(winner.unresolved_type(), STT_OBJECT);
    assert_eq!(sections, [11, 0, 13]);

    select_common(&mut winner, 12, 16, STT_OBJECT, &mut sections, 0, |e| events.push(e));
    assert!(select(&mut winner, weak, STB_WEAK, policy, false, |_| false, |e| events.push(e)).is_none());
    assert!(matches!(winner.def, Definition::Common { size: 24, align: 16 }));
    assert!(select(&mut winner, strong, STB_GLOBAL, policy, false, |_| false, |e| events.push(e)).is_none());
    select_common(&mut winner, 32, 32, STT_OBJECT, &mut sections, 2, |e| events.push(e));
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
    select_common(&mut winner, 8, u64::MAX, STT_NOTYPE, &mut [], 4, |e| events.push(e));
    assert_eq!(events, [Displaced::Demand(file)]);
    assert!(matches!(winner.def, Definition::Common { size: 8, align } if align == 1 << 63));
    winner.rank = RANK_WEAK;
    winner.unique = UniqueState::SELECTED;
    let selected = InputSymbolId::from_usize_unchecked(3, 2);
    winner.def = Definition::Section(selected);
    select_common(&mut winner, 9, 8, STT_NOTYPE, &mut [], 4, |e| events.push(e));
    assert_eq!(winner.def.section(), Some(selected));
    assert_eq!(events, [Displaced::Demand(file)]);
}
