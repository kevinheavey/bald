//! The jumps that moved functions leave, which `bald_dwarf_retire::jumps` describes.
use bald_elf_replace_plan::Plan;

/// Where object `k` leaves jumps.
pub(crate) fn of(plan: &Plan, k: usize) -> Vec<u64> {
    if plan.thunks.is_empty() {
        return Vec::new();
    }
    let pinned: rustc_hash::FxHashSet<u64> = plan.defined[k].values().map(|pinned| pinned.address).collect();
    plan.thunks.iter().map(|&(at, _)| at).filter(|at| pinned.contains(at)).collect()
}
