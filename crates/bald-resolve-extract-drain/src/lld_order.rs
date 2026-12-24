//! Archive extraction in LLD input order.
use crate::{DrainState, serial_step};
use anyhow::Result;
use bald_resolve_extract_chosen::MemberSymbols;
use bald_resolve_extract_queue::repeats::Repeats;
use bald_resolve_extract_queue::{Cause, QueueEntry};
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_extract_waiting::Waiting;
use bald_resolve_lazy_table::{EntryRef, raise_definition_state};
type Bindings = rustc_hash::FxHashMap<usize, Binding>;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    Unseen,
    DsoWeak,
    DsoStrong,
    RegularWeak,
    RegularStrong,
}
/// Drain the queue from `head` depth first, each reference when lld reads
/// it. `causes` name every reference's referrer.
#[inline(never)]
pub(crate) fn settle<'a, 'link, 'table, M, R, E>(
    par: &bald_par::Par,
    mut state: DrainState<'_, '_, 'link, 'table>,
    members: &M,
    rename: &R,
    head: &mut usize,
    on_extract: &mut E,
) -> Result<()>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    E: FnMut(usize, Option<Cause<'link>>),
{
    let (lazy, read_definitions) = (state.lazy, state.read_definitions);
    let DrainState { chosen, queue, causes, live, .. } = &mut state;
    // When lld takes up a reference made when it read input `at`: then, if
    // it has read the member the reference extracts, or when it reads it.
    let when = |entry: &QueueEntry<'_>, at: usize| entry.target().max(at);
    let end = live.len();
    let reference_order = bald_resolve_extract_queue::order::ReferenceOrder::new(read_definitions);
    // The references queued so far, by when lld takes them up (sorted once:
    // there are many), and deferred references in stable per-input queues.
    // Only DSO demands need binding history; ordinary archive links allocate nothing.
    let mut regular_bindings: Bindings = read_definitions
        .iter()
        .filter(|event| event.reference)
        .map(|event| (std::ptr::from_ref(event.state) as usize, Binding::Unseen))
        .collect();
    let bound = bald_resolve_extract_queue::repeats::AddressFilter::new(regular_bindings.keys().copied());
    let names = |entry: EntryRef<'table>| bound.may_hold(std::ptr::from_ref(entry.state(lazy)) as usize);
    let names = (!regular_bindings.is_empty()).then_some(&names as &(dyn Fn(EntryRef<'table>) -> bool + Sync));
    // Idle link-pool workers split the members' symbols while this thread
    // sets up and drains: the drain does not wait for them (on ruff, waiting
    // for every member's walk held it 1-2 ms), and a member whose walk is
    // not built yet takes the plain walk.
    let walks = bald_resolve_extract_walks::Walks::new(end);
    let stop = std::sync::atomic::AtomicBool::new(false);
    // The filter spares nearly every name the hash lookup.
    let binds = |bindings: &Bindings, name: bald_resolve_lazy_table::EntryRef<'table>| {
        let key = std::ptr::from_ref(name.state(lazy)) as usize;
        bound.may_hold(key) && bindings.contains_key(&key)
    };
    let omit_member_causes = chosen.lld_omit_member_causes;
    par.in_place_scope(|par, scope| {
        scope.spawn(|par, _| walks.fill(par, lazy, end, members, names, &stop));
        let drained = (|| -> Result<()> {
            let mut setup = |par: &bald_par::Par| {
                // A repeat of a pending plain reference decides nothing (see `Repeats`),
                // unless a report reads its cause or a DSO's reference binds its name.
                let mut repeats = Repeats::new(omit_member_causes, lazy.name_key_bound());
                let mut read = Vec::with_capacity(queue.len() - *head);
                for (position, entry) in queue.iter_mut().enumerate().skip(*head) {
                    // Option/glob roots were queued first, so the stable queue rank
                    // puts script reads after them at the same end-of-input frontier.
                    let referrer = if entry.late_expression {
                        end
                    } else if entry.early {
                        0
                    } else {
                        match causes.get(position) {
                            Some(&(_, WhyReferrer::File(file))) => file.index(),
                            _ => end,
                        }
                    };
                    let at = when(entry, referrer);
                    let name = entry.entry;
                    if !repeats.skip(entry, at, || binds(&regular_bindings, name)) {
                        read.push((at, position));
                    }
                }
                bald_resolve_extract_waiting::initial::sort(par, &mut read, end.saturating_add(1));
                let waiting = Waiting::new(end);
                *head = queue.len();
                let mut eager_strong = rustc_hash::FxHashMap::<usize, usize>::default();
                if !regular_bindings.is_empty() {
                    for (position, entry) in queue.iter().enumerate() {
                        let key = std::ptr::from_ref(entry.entry.state(lazy)) as usize;
                        if let Some(&(_, WhyReferrer::File(file))) = causes.get(position)
                            && bound.may_hold(key)
                            && regular_bindings.contains_key(&key)
                            && reference_order.get(file.index(), entry.entry.state(lazy)) == 0
                        {
                            eager_strong
                                .entry(key)
                                .and_modify(|at| *at = (*at).min(file.index()))
                                .or_insert(file.index());
                        }
                    }
                }
                (repeats, read, waiting, eager_strong)
            };
            let (mut repeats, read, mut waiting, eager_strong) = setup(par);
            let mut next_read = 0;
            let mut now = 0;
            let mut defined = 0;
            let mut stack = Vec::new();
            loop {
                chosen.causal_only = !stack.is_empty();
                let position = match stack.pop() {
                    Some(position) => position,
                    None => {
                        // Reads visit the queue out of position order: fetch an
                        // entry and its cause early, then, once cached, its state.
                        if let Some(&(_, far)) = read.get(next_read + 32) {
                            bald_parallel_write::prefetch_read(&queue[far]);
                            if let Some(cause) = causes.get(far) {
                                bald_parallel_write::prefetch_read(cause);
                            }
                        }
                        if let Some(&(_, ahead)) = read.get(next_read + 16) {
                            queue[ahead].entry.prefetch(lazy);
                        }
                        let next = match (read.get(next_read), waiting.peek()) {
                            (Some(&first), Some(queued)) if queued < first => waiting.pop(),
                            (Some(&first), _) => {
                                next_read += 1;
                                Some(first)
                            }
                            (None, _) => waiting.pop(),
                        };
                        let Some((at, position)) = next else {
                            return Ok(());
                        };
                        now = at;
                        let symbol = match causes.get(position) {
                            Some(&(_, WhyReferrer::File(file))) if file.index() == now => {
                                reference_order.get(now, queue[position].entry.state(lazy))
                            }
                            _ => 0,
                        };
                        // Native objects publish definitions first; shared libraries
                        // publish them at their exact dynsym point, between references.
                        while let Some(event) = read_definitions.get(defined)
                            && event.point() <= (now, symbol)
                        {
                            if !event.reference {
                                raise_definition_state(event.state, event.value);
                            } else if let Some(binding) =
                                regular_bindings.get_mut(&(std::ptr::from_ref(event.state) as usize))
                            {
                                // Shared declarations preserve their first binding;
                                // extracted regular references establish their own provenance.
                                if *binding == Binding::Unseen {
                                    *binding = if event.value == bald_resolve_lazy_table::Definition::Weak {
                                        Binding::DsoWeak
                                    } else {
                                        Binding::DsoStrong
                                    };
                                }
                            }
                            defined += 1;
                        }
                        position
                    }
                };
                if let Some(&(_, WhyReferrer::File(file))) = causes.get(position) {
                    let entry = queue[position].entry;
                    let state = entry.state(lazy);
                    let key = std::ptr::from_ref(state) as usize;
                    let dso = reference_order.get(file.index(), state) != 0;
                    if dso
                        && file.index() < lazy.order().archive_start(queue[position].target())
                        && eager_strong.get(&(key)).is_none_or(|at| *at > now)
                        && matches!(regular_bindings.get(&(key)), Some(Binding::DsoWeak | Binding::RegularWeak))
                    {
                        continue;
                    }
                    if !dso && let Some(binding) = bound.may_hold(key).then(|| regular_bindings.get_mut(&key)).flatten()
                    {
                        *binding = Binding::RegularStrong;
                    }
                }
                // A name defined since the reference was made needs nothing more.
                let entry = &mut queue[position];
                entry.after_provider |= !entry.upgrade_common;
                // Only the initial root ordering reads referrers. References added
                // below are processed relative to `now`; retain their causes only
                // when the owner requests an extraction report.
                let member_causes = !chosen.lld_omit_member_causes;
                chosen.read_at = now;
                let extracted = serial_step::<true, _, _, _>(
                    lazy,
                    chosen,
                    members,
                    rename,
                    member_causes,
                    queue,
                    causes,
                    live,
                    position,
                    on_extract,
                    None,
                    (None, Some(&walks)),
                )?;
                let Some(member) = extracted else {
                    continue;
                };
                if !regular_bindings.is_empty() {
                    let mut bind = |entry: EntryRef<'table>, weak: bool| {
                        let state = std::ptr::from_ref(entry.state(lazy)) as usize;
                        if let Some(binding) = bound.may_hold(state).then(|| regular_bindings.get_mut(&state)).flatten()
                        {
                            *binding = if !weak || *binding == Binding::RegularStrong {
                                Binding::RegularStrong
                            } else {
                                Binding::RegularWeak
                            };
                        }
                    };
                    // Few names are bound: the walks list a member's references to them.
                    match walks.bound_references(member) {
                        Some(references) => references.iter().for_each(|&(entry, weak)| bind(entry, weak)),
                        None => {
                            if let (Some(symbols), Some(names)) = (members(member), names) {
                                bald_resolve_extract_walks::bound_references_of(symbols, names, bind);
                            }
                        }
                    }
                }
                if let Some(frontiers) = &mut chosen.lld_frontiers {
                    frontiers[member] = now;
                }
                let at = if now < live.len() { lazy.order().archive_start(now) } else { now };
                if at > lazy.order().archive_start(member) {
                    chosen.load_at.push((member, at));
                }
                // The member's references, in symbol order, come first.
                let first = stack.len();
                for position in *head..queue.len() {
                    match when(&queue[position], now) {
                        at if at == now => stack.push(position),
                        // One to a member extracted by then settles nothing.
                        _ if live[queue[position].target()] => {}
                        // Read after `now`, so when its provider is.
                        at => {
                            let name = queue[position].entry;
                            if !repeats.skip(&mut queue[position], at, || binds(&regular_bindings, name)) {
                                waiting.push((at, position));
                            }
                        }
                    }
                }
                stack[first..].reverse();
                *head = queue.len();
            }
        })();
        stop.store(true, std::sync::atomic::Ordering::Relaxed);
        drained
    })
}
