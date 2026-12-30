use crate::events::Reads;
use anyhow::Result;
use bald_archive_extract::{Frontier, IdState, SymbolIds, member_order::ScheduledMembers};
use rustc_hash::FxHashSet;
type Member = (usize, u64);

pub fn extend<F, S>(
    state: IdState,
    reads: Reads,
    definer: impl FnMut(usize) -> Option<Member>,
    load: F,
    schedule: impl FnMut(Member, usize) -> u64,
) -> Result<(FxHashSet<Member>, IdState)>
where
    F: FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
    S: SymbolIds,
{
    extend_with_retry(state, reads, definer, load, schedule, |_, _, _| None, |_, _| None)
}

pub fn extend_with_retry<F, S>(
    mut state: IdState,
    mut reads: Reads,
    mut definer: impl FnMut(usize) -> Option<Member>,
    mut load: F,
    mut schedule: impl FnMut(Member, usize) -> u64,
    mut retry: impl FnMut(usize, Member, &FxHashSet<Member>) -> Option<Member>,
    mut after: impl FnMut(usize, Member) -> Option<Member>,
) -> Result<(FxHashSet<Member>, IdState)>
where
    F: FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
    S: SymbolIds,
{
    anyhow::ensure!(state.can_extend(), "cannot extend unresolved archive claims");
    let mut members = ScheduledMembers::default();
    loop {
        let next_read = match (reads.definitions.last(), reads.references.last()) {
            (Some(definition), Some(reference)) => Some(definition.0.min(reference.0)),
            (Some(definition), None) => Some(definition.0),
            (None, Some(reference)) => Some(reference.0),
            (None, None) => None,
        };
        if let Some(event) = next_read.filter(|&at| members.next_event().is_none_or(|next| at <= next)) {
            // A root batch is sorted once. If another input arrives before it
            // drains, transfer its remainder to the dynamic heap once only.
            let first = reads.definitions.partition_point(|read| read.0 > event);
            state.add_definitions(reads.definitions.drain(first..).map(|(_, id)| id))?;
            let roots = std::iter::from_fn(|| {
                reads.references.last().filter(|read| read.0 == event)?;
                reads.references.pop().map(|(_, id)| id)
            });
            members.add_roots(&mut state, roots, &mut definer, &mut schedule)?;
        } else if !members.step_with_retry(
            &mut state,
            &mut definer,
            &mut load,
            &mut schedule,
            &mut retry,
            &mut after,
        )? {
            break;
        }
    }
    Ok((members.into_pulled(), state))
}
