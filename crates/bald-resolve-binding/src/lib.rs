//! Bind one ordinary ELF symbol occurrence: record an undefined reference or
//! select an object-file definition. The shard handles diagnostic policy and
//! formatting after a collision, while retaining the original winner.
use bald_elf_types::{STB_WEAK, STT_NOTYPE, STT_TLS};
use bald_global_record::{
    Definition, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, TLS_PLAIN_REFERENCE, TLS_REFERENCE, UniqueState,
};
use bald_input_types::InputSymbolId;
use bald_resolve_shard_state::ShardGlobalId;
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};

#[cfg(kani)]
mod binding_proofs;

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

// The per-symbol loop needs this inlined across the crate boundary.
#[inline(always)]
pub fn select(
    mut g: bald_global_record::table::GlobalMut<'_, '_>,
    source: InputSymbolId,
    binding: u8,
    policy: DefinitionPolicy,
    extracted: bool,
    loaded_before: impl Fn(InputSymbolId) -> bool,
    displaced: impl FnOnce(bald_global_record::table::GlobalRef<'_, '_>),
) -> Option<Collision> {
    let lld_duplicates = policy.lld_duplicates;
    let allow_multiple_def = policy.allow_multiple_def;
    let weak = binding == STB_WEAK;
    let unique = lld_duplicates && binding == bald_elf_types::STB_GNU_UNIQUE;
    if g.rank() == RANK_UNDEF {
        displaced(g.as_ref());
        g.set_def(Definition::Section(source));
        g.set_unique(if unique { UniqueState::SELECTED } else { UniqueState::NONE });
        g.set_rank(if weak || unique { RANK_WEAK } else { RANK_STRONG });
        return None;
    }
    // An ordinary UNIQUE loses to the selected WEAK in arrival order.
    // Only extracted archive members can reverse that weak ordering.
    if unique
        && g.rank() == RANK_WEAK
        && g.unique() != UniqueState::SELECTED
        && !extracted
        && !matches!(g.def(), Definition::Section(previous) if loaded_before(previous))
    {
        if g.unique() == UniqueState::NONE {
            g.set_unique(UniqueState::lost(source.file.index()));
        }
        return None;
    }
    let rank = if weak || unique { RANK_WEAK } else { RANK_STRONG };
    let previous_unique = (unique || (lld_duplicates && rank == RANK_STRONG))
        && matches!(g.rank(), RANK_WEAK | RANK_COMMON)
        && (g.unique() == UniqueState::SELECTED || (g.unique().is_lost() && !(unique && g.rank() == RANK_WEAK)));
    let unique_collision = (unique && g.rank() == RANK_STRONG) || previous_unique;
    if (rank == RANK_STRONG && g.rank() == RANK_STRONG || unique_collision)
        && !(allow_multiple_def && unique_collision && (rank > g.rank() || (unique && g.rank() == RANK_COMMON)))
    {
        return (!allow_multiple_def).then_some(Collision { previous_unique });
    }
    let earlier_weak = rank == RANK_WEAK
        && g.rank() == RANK_WEAK
        && matches!(g.def(), Definition::Section(previous) if loaded_before(previous));
    if unique && g.rank() == RANK_WEAK && !earlier_weak && g.unique() == UniqueState::NONE {
        g.set_unique(UniqueState::lost(source.file.index()));
    }
    // UNIQUE ties WEAK in arrival order but outranks COMMON.
    // A scalar rank cannot express both relations.
    if rank > g.rank() || earlier_weak || (unique && g.rank() == RANK_COMMON) {
        let lost_unique = if g.unique() == UniqueState::SELECTED {
            // Only a section definition is ever selected as unique.
            UniqueState::lost(g.def().section().unwrap().file.index())
        } else {
            g.unique()
        };
        displaced(g.as_ref());
        g.set_def(Definition::Section(source));
        g.set_rank(rank);
        g.set_unique(if unique {
            UniqueState::SELECTED
        } else if rank == RANK_WEAK {
            lost_unique
        } else {
            UniqueState::NONE
        });
    }
    None
}

// The per-symbol loop needs this inlined; plain #[inline] left a call (w6 +0.33%).
#[inline(always)]
pub fn observe_reference(
    lld: bool,
    undefined_types: &mut UndefinedTypes,
    index: ShardGlobalId,
    mut global: bald_global_record::table::GlobalMut<'_, '_>,
    declaration: Declaration,
    tls_touched: &mut Vec<u32>,
) {
    // Visibility and variant conventions were merged by the caller.
    // Another plain NOTYPE reference cannot refine this state.
    if declaration.symbol_type == STT_NOTYPE && global.strong_ref().is_some() && global.tls() & TLS_PLAIN_REFERENCE != 0
    {
        return;
    }
    if declaration.symbol_type == STT_TLS {
        global.set_tls(global.tls() | TLS_REFERENCE);
        tls_touched.push(index.get());
    } else {
        global.set_tls(global.tls() | TLS_PLAIN_REFERENCE);
    }
    undefined_types.observe(lld, index.index(), global, declaration);
}
