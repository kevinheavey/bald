//! Archive extraction in GNU scan order or LLD input order.
//! Speculation preserves the serial live set, extraction order and causes;
//! competing providers trigger an ordered replay through `Chosen`.
use anyhow::Result;
use bald_resolve_extract_chosen::{Chosen, MemberSymbols, OrderedClaim, later_provider};
use bald_resolve_extract_queue::{Cause, QueueEntry, ReadDefinition};
use bald_resolve_extract_speculate::{drain_pool, speculate};
use bald_resolve_extract_symbols::{Record, raise_and_record_definitions, raise_and_record_listed, raise_definitions};
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_extract_waiting::scan::Waiting;
use bald_resolve_extract_walks::lists::MemberLists;
use bald_resolve_lazy_buffers::seen::DefinitionSet;
use bald_resolve_lazy_providers::MemberIndex;
use bald_resolve_lazy_table::{Definition, EntryRef, LazyTable};
use bald_resolve_scan_order::{ScanOrder, Visit};
use rustc_hash::FxHashMap;
use std::cell::Cell;
use std::collections::BTreeSet;
mod lld_order;
const SPECULATION_MIN: usize = 256;
/// Drain state; `causes` tracks `queue` when `want_why` is set.
pub struct DrainState<'s, 'lists, 'link, 'table> {
    pub lazy: &'table LazyTable,
    pub queue: &'s mut Vec<QueueEntry<'table>>,
    pub causes: &'s mut Vec<Cause<'link>>,
    pub live: &'s mut [bool],
    pub chosen: &'s mut Chosen<'link>,
    /// Use a separate pool once member parsing occupies the link pool.
    pub own_pool: &'s Cell<bool>,
    /// LLD definition events, ordered by the point where each input is read.
    pub read_definitions: &'s [ReadDefinition<'table>],
    /// The members' definitions, where GNU ld's order may be walked again.
    pub definitions: Option<&'lists MemberLists<'table>>,
}
/// Drain the queue. `members(index)` returns a lazy member's symbols (None
/// for anything that is not a lazy summary); `on_extract(member, cause)`
/// runs on this thread, in serial extraction order, for every member made
/// live, with the cause of the extracting reference when `want_why` is set.
pub fn drain<'a, 'link, 'table, M, R, E>(
    par: &bald_par::Par,
    members: &M,
    rename: &R,
    want_why: bool,
    state: DrainState<'_, '_, 'link, 'table>,
    on_extract: E,
) -> Result<()>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    E: FnMut(usize, Option<Cause<'link>>),
{
    drain_with_threshold::<SPECULATION_MIN, _, _, _>(par, members, rename, want_why, state, on_extract)
}
/// `drain` with an explicit speculation threshold, for equivalence tests.
#[doc(hidden)]
pub fn drain_with_threshold<'a, 'link, 'table, const MINIMUM: usize, M, R, E>(
    par: &bald_par::Par,
    members: &M,
    rename: &R,
    want_why: bool,
    mut state: DrainState<'_, '_, 'link, 'table>,
    mut on_extract: E,
) -> Result<()>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    E: FnMut(usize, Option<Cause<'link>>),
{
    let DrainState { lazy, own_pool, read_definitions, definitions, .. } = state;
    let DrainState { queue, causes, live, chosen, .. } = &mut state;
    // lld decides every reference when it reads it.
    let late =
        if chosen.lld_order() { Vec::new() } else { take_late_references(queue, causes, want_why, chosen.in_order()) };
    chosen.start_drain(queue.len());
    let mut head = 0usize;
    let state = DrainState { lazy, queue, causes, live, chosen, own_pool, read_definitions, definitions };
    settle::<MINIMUM, _, _, _>(par, members, rename, want_why, state, &mut head, &mut on_extract)?;
    // Each late reference is decided once everything read before it has
    // settled, and what it extracts settles before the next one.
    for (entry, cause) in late {
        if chosen.needs_restart() {
            break;
        }
        if entry.settled(lazy) {
            if entry.in_group {
                // What defines the name may come after the group, where GNU
                // ld's next pass over it extracts the member first.
                chosen.contest();
            }
            continue;
        }
        if live[entry.target()] {
            continue;
        }
        queue.push(entry);
        causes.extend(cause);
        let state = DrainState { lazy, queue, causes, live, chosen, own_pool, read_definitions, definitions };
        settle::<MINIMUM, _, _, _>(par, members, rename, want_why, state, &mut head, &mut on_extract)?;
    }
    if !chosen.needs_restart() {
        chosen.settle_unproved((lazy, members), queue, live);
    }
    Ok(())
}
/// Take the references read after their symbol's first provider out of the
/// queue, in order, with their causes. Draining in GNU ld's scan order, a
/// reference whose provider's group is scanned again waits for that visit
/// in the queue instead.
fn take_late_references<'link, 'table>(
    queue: &mut Vec<QueueEntry<'table>>,
    causes: &mut Vec<Cause<'link>>,
    want_why: bool,
    in_order: bool,
) -> Vec<(QueueEntry<'table>, Option<Cause<'link>>)> {
    let is_late = |entry: &QueueEntry<'_>| entry.after_provider && !(in_order && entry.in_group);
    if !queue.iter().any(is_late) {
        return Vec::new();
    }
    let mut late = Vec::new();
    let mut kept = 0;
    for index in 0..queue.len() {
        let entry = queue[index];
        let cause = want_why.then(|| causes[index]);
        if is_late(&entry) {
            late.push((entry, cause));
        } else {
            queue[kept] = entry;
            if let Some(cause) = cause {
                causes[kept] = cause;
            }
            kept += 1;
        }
    }
    queue.truncate(kept);
    causes.truncate(if want_why { kept } else { causes.len() });
    late
}
/// Drain the queue from `head` until nothing more is queued.
fn settle<'a, 'link, 'table, const MINIMUM: usize, M, R, E>(
    par: &bald_par::Par,
    members: &M,
    rename: &R,
    want_why: bool,
    mut state: DrainState<'_, '_, 'link, 'table>,
    head: &mut usize,
    on_extract: &mut E,
) -> Result<()>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    E: FnMut(usize, Option<Cause<'link>>),
{
    if state.chosen.in_order() {
        return settle_in_scan_order(state, members, rename, head, on_extract);
    }
    if state.chosen.lld_order() {
        return lld_order::settle(par, state, members, rename, head, on_extract);
    }
    let lazy = state.lazy;
    let DrainState { chosen, queue, causes, live, own_pool, .. } = &mut state;
    while *head < queue.len() && !chosen.needs_restart() {
        let end = queue.len();
        // COMMON upgrades are decided serially: their state may still rise
        // into the value that extracts them.
        let segment_end =
            queue[*head..end].iter().position(|entry| entry.upgrade_common).map_or(end, |offset| *head + offset);
        let serial_reasons = want_why
            && !chosen.causal_only
            && bald_resolve_extract_chosen::reasons::needs_serial(lazy, members, &queue[*head..segment_end], live);
        if segment_end - *head < MINIMUM.max(1) || serial_reasons {
            let stop = segment_end.max(*head + 1).min(end);
            while *head < stop && !chosen.needs_restart() {
                serial_step::<false, _, _, _>(
                    lazy,
                    chosen,
                    members,
                    rename,
                    want_why,
                    queue,
                    causes,
                    live,
                    *head,
                    on_extract,
                    None,
                    (None, None),
                )?;
                *head += 1;
            }
            continue;
        }
        *head = speculate(
            par,
            own_pool.get().then(drain_pool).flatten(),
            lazy,
            chosen,
            members,
            rename,
            want_why,
            queue,
            causes,
            live,
            *head..segment_end,
            on_extract,
        )?;
    }
    Ok(())
}
/// Drain serially in GNU ld's archive-map order, with referrers in `causes`.
/// Each reference waits for the next visit to its provider's archive.
/// Visits sweep members in order until no extraction occurs. A backward
/// reference waits for the next sweep unless a later member also provides
/// it. Names already defined when the map passes them stay skipped, even
/// if a later COMMON would otherwise upgrade them.
#[cold]
#[inline(never)]
fn settle_in_scan_order<'a, 'link, 'table, M, R, E>(
    mut state: DrainState<'_, '_, 'link, 'table>,
    members: &M,
    rename: &R,
    head: &mut usize,
    on_extract: &mut E,
) -> Result<()>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>>,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    E: FnMut(usize, Option<Cause<'link>>),
{
    let (lazy, read_definitions, listed) = (state.lazy, state.read_definitions, state.definitions);
    let DrainState { chosen, queue, causes, live, .. } = &mut state;
    let order = lazy.order();
    let mut pending = Waiting::default();
    // The visits of references whose member is already live: popping one
    // only advances the script walk and group passes, so only its visit is
    // kept, and it is passed over in order before the next popped reference.
    let mut passed = BTreeSet::new();
    // The last input at each group rank, for members a later visit loads.
    let mut last_at: Option<FxHashMap<u32, usize>> = None;
    for (position, entry) in queue.iter().enumerate().skip(*head) {
        let from = causes.get(position).and_then(|cause| chosen.map_walk.script_source(lazy, cause.0)).unwrap_or_else(
            || match (causes.get(position), chosen.visits()) {
                (Some(&(_, WhyReferrer::File(file))), Some(visits)) => visits[file.index()],
                _ => Visit::default(),
            },
        );
        let target = entry.target();
        wait(&mut pending, &mut passed, live, (order.next_visit(target, from), 0), target, position);
    }
    *head = queue.len();
    // The names the members extracted in the current visit define, as
    // commons too (that another member provides too: a reference to any
    // other is to them).
    let mut defined = (Visit::default(), DefinitionSet::new(lazy.name_key_bound(), lazy.is_partitioned()));
    while let Some((visit, sweep, position)) = pending.pop() {
        pass_over(lazy, chosen, &mut passed, visit.sweep_key(sweep));
        let script_growth = chosen.map_walk.script_visit(lazy, visit);
        if !chosen.group_passes.allows(visit) && !script_growth {
            continue;
        }
        if live[queue[position].target()] {
            pending.discard_current(queue[position].target());
            continue;
        }
        chosen.map_walk.advance(lazy, members, (visit, sweep, queue[position].target()), read_definitions);
        if !chosen.map_walk.script_allows(lazy, &queue[position], causes.get(position).map(|cause| cause.0)) {
            continue;
        }
        if defined.0 != visit {
            defined.0 = visit;
            defined.1.clear();
        }
        let entry = queue[position];
        let (key, archive) = (entry.entry.key(), order.archive_start(entry.target()));
        if entry.upgrade_common && chosen.map_walk.skipped(key, entry.target()) {
            if entry.definition_state(lazy) == Definition::Common {
                // Another archive's definition may still come: a later one's,
                // or on the group's next pass that of any in the group.
                let again = order.grouped(entry.target()) && chosen.group_passes.active();
                let same = again.then(|| (visit.next_group_pass(), entry.member));
                let next = lazy.strong_providers(entry.entry).filter_map(|member| {
                    let next = order.next_visit(member.index(), visit);
                    let ahead = next > visit && (again || next.group_pass().1 <= visit.group_pass().1);
                    ahead.then_some((next, Some(member)))
                });
                if let Some((next, member)) = next.chain(same).min_by_key(|&(next, _)| next) {
                    queue[position].member = member;
                    pending.push((next, 0), queue[position].target(), position);
                }
            }
            continue;
        }
        if entry.upgrade_common && chosen.strong_before(order, entry.entry, visit) {
            continue;
        }
        if !entry.upgrade_common
            && (defined.1.contains(key) || (entry.entry.dup() && chosen.walked.contains(&(key, archive))))
        {
            continue;
        }
        chosen.visit = visit;
        let extracted = serial_step::<false, _, _, _>(
            lazy,
            chosen,
            members,
            rename,
            true,
            queue,
            causes,
            live,
            position,
            on_extract,
            Some(&mut defined.1),
            (listed, None),
        )?;
        let Some(extracted) = extracted else {
            continue;
        };
        if let Some(visits) = chosen.visits_mut() {
            visits[extracted] = visit;
        }
        if visit > order.read(extracted) {
            let last = last_at.get_or_insert_with(|| {
                (0..order.inputs()).map(|input| (order.read(input).group_pass().0, input)).collect()
            });
            let at = last.get(&visit.group_pass().0).copied().unwrap_or(extracted);
            chosen.load_at.push((extracted, at));
        }
        if let Some((symbols, metadata, entries)) = members(extracted) {
            chosen.map_walk.extracted(extracted, visit, symbols, metadata, entries);
            chosen.group_passes.extracted(lazy, (extracted, visit), symbols, metadata, entries, rename);
        }
        for (position, entry) in queue.iter_mut().enumerate().skip(*head) {
            let target = entry.target();
            let (next, mut next_sweep) = order.next_sweep(target, (visit, sweep), extracted);
            if next == visit
                && target < extracted
                && entry.entry.dup()
                && let Some(later) = later_provider(members, order, entry, extracted)
            {
                entry.member = MemberIndex::new(later);
                entry.blocked = order.blocks(later, extracted);
                next_sweep = sweep;
            }
            wait(&mut pending, &mut passed, live, (next, next_sweep), entry.target(), position);
        }
        *head = queue.len();
    }
    pass_over(lazy, chosen, &mut passed, u128::MAX);
    Ok(())
}
/// Queue a reference, or only its visit when its member is already live:
/// such a reference is passed over whenever it is popped.
#[inline]
fn wait(
    pending: &mut Waiting,
    passed: &mut BTreeSet<u128>,
    live: &[bool],
    (visit, sweep): (Visit, u32),
    target: usize,
    position: usize,
) {
    if live[target] {
        passed.insert(visit.sweep_key(sweep));
    } else {
        pending.push((visit, sweep), target, position);
    }
}
/// Pass over the live references' visits up to `until`, in order, as
/// popping them would: each only advances the script walk and group passes,
/// which repeat nothing for a visit seen again.
#[inline]
fn pass_over(lazy: &LazyTable, chosen: &mut Chosen<'_>, passed: &mut BTreeSet<u128>, until: u128) {
    while let Some(&key) = passed.first()
        && key <= until
    {
        passed.pop_first();
        let (visit, _) = Visit::from_sweep_key(key);
        chosen.map_walk.script_visit(lazy, visit);
        chosen.group_passes.allows(visit);
    }
}
/// Claims and records what `member` defines, in the ordered GNU walk.
struct OrderedRecord<'s> {
    order: &'s ScanOrder,
    member: usize,
    archive: usize,
    claim: OrderedClaim,
}
impl<'link> Record<'_, Chosen<'link>, DefinitionSet> for OrderedRecord<'_> {
    #[inline]
    fn record(
        &self,
        chosen: &mut Chosen<'link>,
        recorded: &mut DefinitionSet,
        definition: EntryRef<'_>,
        state: Definition,
    ) {
        let key = definition.key();
        let duplicate = definition.dup();
        if definition.multi() || (duplicate && state == Definition::Weak) {
            chosen.claim_ordered_name(self.order, self.member, key, self.claim);
        }
        recorded.insert(key);
        if duplicate {
            chosen.walked.insert((key, self.archive));
        }
    }
}
/// The members' definitions the ordered GNU walk may use instead of their
/// symbols, and LLD's walks.
type Walked<'s, 'table> = (Option<&'s MemberLists<'table>>, Option<&'s bald_resolve_extract_walks::Walks<'table>>);
/// Decide the reference at `position`, and return the member it extracts.
#[expect(clippy::too_many_arguments)]
pub(crate) fn serial_step<'a, 'link, 'table, const LLD: bool, M, R, E>(
    lazy: &'table LazyTable,
    chosen: &mut Chosen<'link>,
    members: &M,
    rename: &R,
    want_why: bool,
    queue: &mut Vec<QueueEntry<'table>>,
    causes: &mut Vec<Cause<'link>>,
    live: &mut [bool],
    position: usize,
    on_extract: &mut E,
    // Not in the tuple below: Aeneas cannot give back a tuple of both kinds of
    // borrows.
    record_definitions: Option<&mut DefinitionSet>,
    (lists, walks): Walked<'_, 'table>,
) -> Result<Option<usize>>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>>,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    E: FnMut(usize, Option<Cause<'link>>),
{
    let none = Ok(None);
    // GNU's scan pops queue positions in order; lld's walk does not, and
    // its own read order prefetches ahead.
    if !LLD && let Some(ahead) = queue.get(position + 16) {
        ahead.entry.prefetch(lazy);
    }
    let entry = queue[position];
    // A plain reference was queued while its symbol had no definition; one
    // raised since does not stop it from extracting its provider, unless
    // the reference was read after that provider's archive.
    let member = if entry.upgrade_common {
        if !lazy.order().upgrades_commons() {
            return none;
        }
        if chosen.strong_before(lazy.order(), entry.entry, lazy.order().read(entry.target())) {
            return none;
        }
        if entry.definition_state(lazy) != Definition::Common {
            // A member another upgrade took defines the name: GNU ld's scan
            // may reach this one's archive first.
            if entry.member.is_some_and(|m| !live[m.index()]) {
                chosen.contest();
            }
            return none;
        }
        entry.member.map(|member| member.index()).filter(|&member| !live[member])
    } else {
        entry.wanted(lazy, live)
    };
    let Some(member) = member else {
        return none;
    };
    // Draining in lld's order, a name defined since settles the reference:
    // no provider needs a claim.
    let claims = !LLD;
    if claims && !chosen.admits(lazy, &entry, member) {
        return none;
    }
    live[member] = true;
    if let Some(triggers) = &mut chosen.triggers {
        triggers.push((member, entry.entry.key()));
    }
    if !LLD {
        chosen.note_lld_pick(lazy, &entry, member);
    }
    let cause = chosen.extraction_cause(lazy, member, members, (queue, causes), position);
    on_extract(member, cause);
    if let Some(symbols) = members(member) {
        let listed = lists.and_then(|lists| lists.member(member));
        let references = listed.map(|(_, references)| references);
        if claims {
            chosen.note_lld_definitions(member, symbols);
            if record_definitions.is_none() {
                chosen.claim_multi_names(lazy, &entry, member, symbols);
            }
        }
        if !LLD {
            if let Some(recorded) = record_definitions {
                let order = lazy.order();
                let archive = order.archive_start(member);
                let claim = chosen.ordered_claim(lazy, &entry, member);
                let record = OrderedRecord { order, member, archive, claim };
                match listed {
                    Some((definitions, _)) => raise_and_record_listed(lazy, definitions, &record, chosen, recorded),
                    None => raise_and_record_definitions(lazy, symbols, &record, chosen, recorded)?,
                }
            } else {
                raise_definitions(lazy, symbols)?;
            }
        }
        if !LLD {
            chosen.shared_commons.selected((member, chosen.visit), symbols.0, symbols.1, symbols.2);
        }
        let (append, why) = (bald_resolve_extract_walks::append::<LLD, _>, (rename, want_why));
        append(walks, references, lazy, chosen, symbols, why, member, live, (queue, causes))?;
    }
    Ok(Some(member))
}
