//! The parallel steps of archive extraction's drain: a segment of the
//! queue drained at once, with the live set, extraction order and causes
//! the serial drain would give.
use anyhow::Result;
use bald_input_types::LazySym;
use bald_resolve_extract_chosen::{Chosen, MemberSymbols, provides};
use bald_resolve_extract_queue::{Cause, QueueEntry};
use bald_resolve_extract_symbols::{append_references, raise_shared_definitions};
use bald_resolve_lazy_table::{Definition, LazyTable};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Workers for the drain's parallel steps. The link pool is busy parsing
/// the members the drain extracts, and its workers steal those older tasks
/// before the drain's own splits; the drain is the critical path.
pub fn drain_pool() -> Option<&'static rayon::ThreadPool> {
    static POOL: bald_par::Once<Option<rayon::ThreadPool>> = bald_par::Once::new();
    POOL.get_or_init(|| {
        bald_execution::build(
            rayon::ThreadPoolBuilder::new()
                .num_threads(rayon::current_num_threads().clamp(2, 8))
                .thread_name(|index| format!("bald-drain-{index}")),
        )
        .ok()
    })
    .as_ref()
}
fn on_drain_pool<R: Send>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    work: impl FnOnce(&bald_par::Par) -> R + Send,
) -> R {
    match pool {
        Some(pool) => par.install_in(pool, work),
        None => work(par),
    }
}
/// Drain `range` in parallel and return the next queue position.
#[expect(clippy::too_many_arguments)]
pub fn speculate<'a, 'link, 'table, M, R, E>(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    lazy: &'table LazyTable,
    chosen: &mut Chosen<'link>,
    members: &M,
    rename: &R,
    want_why: bool,
    queue: &mut Vec<QueueEntry<'table>>,
    causes: &mut Vec<Cause<'link>>,
    live: &mut [bool],
    range: std::ops::Range<usize>,
    on_extract: &mut E,
) -> Result<usize>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    E: FnMut(usize, Option<Cause<'link>>),
{
    let head = range.start;
    let end = range.end;
    let segment = &queue[range];
    let wants = {
        let live: &[bool] = live;
        on_drain_pool(par, pool, |par| segment_wants(par, segment, live, lazy, members))
    };
    let claimed = claim_segment(segment, (chosen, lazy), members, wants);
    for &(offset, member) in &claimed {
        live[member] = true;
        if let Some(symbols) = members(member) {
            chosen.shared_commons.selected((member, chosen.visit), symbols.0, symbols.1, symbols.2);
        }
        let cause = chosen.extraction_cause(lazy, member, members, (queue, causes), head + offset);
        on_extract(member, cause);
    }
    let live: &[bool] = live;
    let chosen: &Chosen = chosen;
    let found = on_drain_pool(par, pool, |par| -> Result<Vec<_>> {
        // References are found before any claimed member's definitions are
        // raised, so each sees the state at the segment start.
        let mut found: Vec<_> = par
            .iter(&claimed)
            .map(|&(_, member)| {
                let (mut entries, mut causes) = (Vec::new(), Vec::new());
                if let Some(symbols) = members(member) {
                    append_references::<false, _>(
                        lazy,
                        chosen,
                        symbols,
                        rename,
                        want_why,
                        member,
                        live,
                        &mut entries,
                        &mut causes,
                    )?;
                }
                Ok((entries, causes))
            })
            .collect::<Result<_>>()?;
        let raised: Vec<Result<()>> = par
            .iter(&claimed)
            .map(|&(_, member)| {
                members(member).map_or(Ok(()), |symbols| {
                    chosen.note_lld_definitions(member, symbols);
                    raise_shared_definitions(lazy, symbols)
                })
            })
            .collect();
        raised.into_iter().collect::<Result<()>>()?;
        let tables = (lazy, chosen, live);
        drop_defined_earlier(par, members, tables, &claimed, &mut found, want_why);
        Ok(found)
    })?;
    bald_parallel_write::append_runs(par, pool, queue, found.iter().map(|(entries, _)| entries.as_slice()));
    bald_parallel_write::append_runs(
        par,
        pool,
        causes,
        found.iter().map(|(_, member_causes)| member_causes.as_slice()),
    );
    Ok(end)
}
/// What the references of a segment want, before any of them claims.
struct Wants {
    /// References to members that are not live, as (offset, member).
    tentative: Vec<(usize, usize)>,
    /// The position of each one's member in `members`.
    slots: Vec<usize>,
    members: Vec<usize>,
    /// The names of each member that more than one archive provides.
    names: Vec<Vec<(usize, u8)>>,
}
fn segment_wants<'a, 'link, 'table, M>(
    par: &bald_par::Par,
    segment: &[QueueEntry<'table>],
    live: &[bool],
    lazy: &LazyTable,
    members: &M,
) -> Wants
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
{
    let tentative: Vec<(usize, usize)> = par
        .iter(segment)
        .enumerate()
        .with_min_len(1024)
        .filter_map(|(offset, entry)| {
            let member = entry.target();
            (!entry.settled(lazy) && !live[member]).then_some((offset, member))
        })
        .collect();
    let mut seen = FxHashMap::default();
    let mut wanted = Vec::new();
    let mut slots = Vec::with_capacity(tentative.len());
    for &(_, member) in &tentative {
        let slot = *seen.entry(member).or_insert(wanted.len());
        if slot == wanted.len() {
            wanted.push(member);
        }
        slots.push(slot);
    }
    let names = par
        .iter(&wanted)
        .with_min_len(64)
        .map(|&member| {
            let Some(symbols) = members(member) else {
                return Vec::new();
            };
            Chosen::multi_names(lazy, symbols).collect()
        })
        .collect();
    Wants { tentative, slots, members: wanted, names }
}
/// Claimed (offset, member) pairs of a segment: the first reference to
/// each member that is not live extracts it, as in the serial drain, unless
/// a reference before it took another provider of the name. A reference
/// read after the provider's archive is queued alone, once everything
/// before it has settled, and claims nothing once its symbol is defined.
fn claim_segment<'a, 'link, 'table, M>(
    segment: &[QueueEntry<'table>],
    (chosen, lazy): (&mut Chosen, &LazyTable),
    members: &M,
    wants: Wants,
) -> Vec<(usize, usize)>
where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>>,
{
    let order = lazy.order();
    let Wants { mut tentative, slots, members: wanted, names } = wants;
    let mut taken = vec![false; wanted.len()];
    let mut kept = 0;
    for index in 0..tentative.len() {
        let (offset, member) = tentative[index];
        let slot = slots[index];
        if taken[slot] || !chosen.admits(lazy, &segment[offset], member) {
            continue;
        }
        // `admits` sees no definition a member claimed before raised.
        if segment[offset].entry.dup()
            && (wanted.iter().zip(&taken)).any(|(&other, &taken)| taken && provides(members, other, &segment[offset]))
        {
            chosen.note_redefined(order, member);
        }
        taken[slot] = true;
        chosen.note_lld_pick(lazy, &segment[offset], member);
        chosen.claim_names(lazy, &segment[offset], member, names[slot].iter().copied());
        tentative[kept] = (offset, member);
        kept += 1;
    }
    tentative.truncate(kept);
    tentative
}
/// The keys of the names among these references that something defines by now.
struct Risen<'found, 'table> {
    lazy: &'found LazyTable,
    entries: std::slice::Iter<'found, QueueEntry<'table>>,
}
impl Iterator for Risen<'_, '_> {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        loop {
            let entry = self.entries.next()?;
            if entry.definition_state(self.lazy) != Definition::None {
                return Some(entry.entry.key());
            }
        }
    }
}
/// Drop each claimed member's references to symbols that it, or a member
/// claimed before it, defines: the serial drain raises those definitions
/// before it scans the reference. `found` is in claim order, and only
/// symbols whose state rose in this segment can be affected. A dropped
/// reference to a name more than one archive provides is noted, as the
/// serial drain notes it once defined.
fn drop_defined_earlier<'a, 'link, 'table, M>(
    par: &bald_par::Par,
    members: &M,
    (lazy, chosen, live): (&LazyTable, &Chosen, &[bool]),
    claimed: &[(usize, usize)],
    found: &mut [(Vec<QueueEntry<'table>>, Vec<Cause<'link>>)],
    want_why: bool,
) where
    'link: 'a,
    'table: 'a,
    M: Fn(usize) -> Option<MemberSymbols<'a, 'link, 'table>> + Sync,
{
    let risen: FxHashSet<usize> =
        par.iter(&*found).flat_map_iter(|(entries, _)| Risen { lazy, entries: entries.iter() }).collect();
    if risen.is_empty() {
        return;
    }
    let first_definer: FxHashMap<usize, usize> = par
        .iter(claimed)
        .enumerate()
        .fold(FxHashMap::default, |mut first, (position, &(_, member))| {
            let Some((symbols, _, resolved)) = members(member) else {
                return first;
            };
            for (symbol, entry) in symbols.iter().zip(resolved) {
                if !matches!(symbol, LazySym::Common(_) | LazySym::Def(_) | LazySym::StrongDef(_)) {
                    continue;
                }
                if let Some(entry) = entry
                    && risen.contains(&entry.key())
                {
                    first
                        .entry(entry.key())
                        .and_modify(|earliest: &mut usize| *earliest = (*earliest).min(position))
                        .or_insert(position);
                }
            }
            first
        })
        .reduce(FxHashMap::default, |mut left, right| {
            for (key, position) in right {
                left.entry(key).and_modify(|earliest| *earliest = (*earliest).min(position)).or_insert(position);
            }
            left
        });
    par.iter_mut(found).enumerate().for_each(|(position, (entries, causes))| {
        let undefined = |entry: &QueueEntry<'_>| {
            let kept = first_definer.get(&entry.entry.key()).is_none_or(|&definer| definer > position);
            if !kept {
                note_dropped(lazy, chosen, live, entry, claimed[position].1);
            }
            kept
        };
        keep(entries, causes, want_why, undefined);
    });
}
/// Note a reference that was dropped because its name is defined, as the serial drain does.
fn note_dropped(lazy: &LazyTable, chosen: &Chosen, live: &[bool], entry: &QueueEntry<'_>, member: usize) {
    let (name, target) = (entry.entry, entry.target());
    if name.multi() {
        chosen.note_defined(lazy, name, member);
    }
    if name.dup() && !live[target] {
        chosen.contest();
    }
}
/// Keep the references that `keeps` accepts, in order, and their causes.
fn keep<'link, 'table>(
    entries: &mut Vec<QueueEntry<'table>>,
    causes: &mut Vec<Cause<'link>>,
    want_why: bool,
    keeps: impl Fn(&QueueEntry<'_>) -> bool,
) {
    let mut kept = 0;
    for index in 0..entries.len() {
        let entry = entries[index];
        if keeps(&entry) {
            entries[kept] = entry;
            if want_why {
                causes[kept] = causes[index];
            }
            kept += 1;
        }
    }
    entries.truncate(kept);
    if want_why {
        causes.truncate(kept);
    }
}
