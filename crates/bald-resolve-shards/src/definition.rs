//! Select an object-file definition. The shard handles diagnostic policy and
//! formatting after a collision, while retaining the original winner.
use super::ResolvePolicy;
use bald_elf_types::STB_WEAK;
use bald_input_types::InputSymbolId;
use bald_resolve_types::{Definition, Global, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, UniqueState};

pub(super) struct Collision {
    pub previous_unique: bool,
}

#[inline(always)]
pub(super) fn select(
    g: &mut Global<'_>,
    source: InputSymbolId,
    binding: u8,
    policy: &ResolvePolicy<'_>,
    extracted: bool,
    loaded_before: impl Fn(InputSymbolId) -> bool,
    displaced: impl FnOnce(&Global<'_>),
) -> Option<Collision> {
    let lld_duplicates = policy.lld_duplicates;
    let allow_multiple_def = policy.allow_multiple_def;
    let weak = binding == STB_WEAK;
    let unique = lld_duplicates && binding == bald_elf_types::STB_GNU_UNIQUE;
    if g.rank == RANK_UNDEF {
        displaced(g);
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
        displaced(g);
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
