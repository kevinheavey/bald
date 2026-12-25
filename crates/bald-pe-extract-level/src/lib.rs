#![forbid(unsafe_code)]

//! Many members of a walk's queue, taken together.
//!
//! The members that wait next to each other in the queue all go before what
//! they queue themselves, so they can be loaded at once. What they define
//! and refer to then has to be read in their order; but only for each name:
//! what happens to one name never depends on another. So every worker takes
//! its own names, and goes through what the members do to those, in order.
//! What that queues is put in order afterwards.
//!
//! The result is the one that taking the members one at a time has.
pub mod providers;

use providers::{Member, Providers, Reference, Words};

use bald_archive_extract::{IdState, Part};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

/// Names, by ID, as a parse lists them or as those new to the walk.
#[derive(Clone, Copy)]
pub enum Names<'p> {
    All(&'p [usize]),
    New(&'p [u32]),
}

impl Names<'_> {
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn len(&self) -> usize {
        match self {
            Names::All(ids) => ids.len(),
            Names::New(ids) => ids.len(),
        }
    }
    fn each(&self, mut take: impl FnMut(usize)) {
        match self {
            Names::All(ids) => ids.iter().for_each(|&id| take(id)),
            Names::New(ids) => ids.iter().for_each(|&id| take(id as usize)),
        }
    }
}

/// A member loaded for the name `reason`, or an object of the command line:
/// what it defines, its weak names, which it defines too, and what it then
/// refers to.
#[derive(Clone, Copy)]
pub struct Turn<'p> {
    pub reason: Option<usize>,
    pub defined: Names<'p>,
    pub weak: &'p [usize],
    pub undefined: Names<'p>,
}

/// Where something happens in a level: later things have greater places.
pub type Place = (u32, u32);

/// What a level does besides changing the names' state, each in order.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Found {
    /// The names to fetch, and the member that provides each.
    pub fetches: Vec<(Place, usize, Member)>,
    /// Where each member's turn ends: what it queues last goes there.
    pub ends: Vec<Place>,
    /// Names nothing defined after the member loaded for them.
    pub claims: Vec<usize>,
    /// The members, by position, loaded for a name that a command-line
    /// object had defined by then.
    pub suspects: Vec<usize>,
    /// Names referenced that no library read provides, in no order.
    pub missed: Vec<usize>,
}

/// How many names a worker takes at a time.
const WIDTH_BITS: u32 = 16;
/// How many members' names are listed at a time.
const JOB: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    /// Something loads for the name.
    Load,
    Define,
    Refer,
    /// What was loaded for the name is read.
    Claim,
    /// A command-line object is read: no name's event.
    End,
}

/// What happens to the name `id`, `at` its place in its job.
#[derive(Clone, Copy)]
struct Event {
    id: u32,
    at: u32,
    what: What,
}

/// A job's events, by the part of the names they are for.
struct Job {
    events: Vec<Event>,
    /// Where each part's start, and the last one's end.
    starts: Vec<u32>,
    /// Where each member's turn ends.
    ends: Vec<u32>,
    names: usize,
}

impl Job {
    fn of(&self, part: usize) -> &[Event] {
        match self.starts.get(part..) {
            Some(&[start, end, ..]) => &self.events[start as usize..end as usize],
            _ => &[],
        }
    }
}

/// List what `turns` do, the `at`th of all of them first, and `repeats`,
/// leaving out what cannot matter as the name is defined already.
fn list(
    (at, turns): (usize, &[Turn<'_>]),
    repeats: &[(usize, usize)],
    state: &IdState,
    by_command_line: &[bool],
) -> Job {
    let (mut listed, mut next, mut names) = (Vec::new(), 0u32, 0);
    let mut note = |id: usize, what: What| {
        next += 1;
        names = names.max(id + 1);
        if what == What::Load || what != What::End && !state.is_defined(id) {
            listed.push(Event { id: id as u32, at: next, what });
        }
        next
    };
    let mut repeats = repeats.iter().peekable();
    let mut ends = Vec::with_capacity(turns.len());
    for (at, turn) in (at..).zip(turns) {
        while let Some(&(_, reason)) = repeats.next_if(|&&(before, _)| before <= at) {
            note(reason, What::Claim);
        }
        if let Some(reason) = turn.reason.filter(|&reason| by_command_line.get(reason).is_some_and(|&by| by)) {
            note(reason, What::Load);
        }
        turn.defined.each(|id| _ = note(id, What::Define));
        turn.weak.iter().for_each(|&id| _ = note(id, What::Define));
        turn.undefined.each(|id| _ = note(id, What::Refer));
        ends.push(match turn.reason {
            Some(reason) => note(reason, What::Claim),
            None => note(0, What::End),
        });
    }
    repeats.for_each(|&(_, reason)| _ = note(reason, What::Claim));
    let part = |event: &Event| (event.id >> WIDTH_BITS) as usize;
    let mut starts = vec![0u32; (names >> WIDTH_BITS) + 2];
    listed.iter().for_each(|event| starts[part(event) + 1] += 1);
    let mut end = 0;
    for start in &mut starts {
        end += *start;
        *start = end;
    }
    let mut free = starts.clone();
    let mut events = vec![Event { id: 0, at: 0, what: What::Load }; listed.len()];
    for event in listed {
        let free = &mut free[part(&event)];
        events[*free as usize] = event;
        *free += 1;
    }
    Job { events, starts, ends, names }
}

/// What happens to one part of the names: places are a job and one in it.
#[derive(Default)]
struct PartFound {
    fetches: Vec<(Place, usize, Member)>,
    claims: Vec<(Place, usize)>,
    suspects: Vec<Place>,
    missed: Vec<usize>,
}

fn go(jobs: &[Job], part: usize, state: &mut Part<'_>, words: &mut Words<'_>) -> PartFound {
    let mut found = PartFound::default();
    let first = part << WIDTH_BITS;
    for (job, listed) in jobs.iter().enumerate() {
        for &Event { id, at, what } in listed.of(part) {
            let (id, place) = (id as usize, (job as u32, at));
            let at = id - first;
            let defined = state.is_defined(at);
            match what {
                What::Load if defined => found.suspects.push(place),
                What::Define => state.define(at),
                What::Refer if !defined => {
                    state.reference(at);
                    match words.refer(at) {
                        Reference::Fetch(member) => found.fetches.push((place, id, member)),
                        Reference::Nothing => {}
                        Reference::Miss => found.missed.push(id),
                    }
                }
                What::Claim if !defined => found.claims.push((place, id)),
                What::Load | What::Refer | What::Claim | What::End => {}
            }
        }
    }
    found
}

/// Take `turns`, in order, and `repeats`: queued members loaded already, each
/// with how many of `turns` go before it and the name it was queued for.
/// Every ID must fit in 32 bits.
pub fn take(
    par: &bald_par::Par,
    (state, providers): (&mut IdState, &mut Providers),
    by_command_line: &[bool],
    turns: &[Turn<'_>],
    repeats: &[(usize, usize)],
) -> Found {
    let known = &*state;
    let count = turns.len().div_ceil(JOB).max(1);
    let jobs: Vec<Job> = (par.into_iter(0..count).with_max_len(1))
        .map(|job| {
            let (start, end) = (job * JOB, ((job + 1) * JOB).min(turns.len()));
            let from = if job == 0 { 0 } else { repeats.partition_point(|&(before, _)| before < start) };
            let to =
                if job + 1 == count { repeats.len() } else { repeats.partition_point(|&(before, _)| before < end) };
            list((start, &turns[start..end]), &repeats[from..to], known, by_command_line)
        })
        .collect();
    let names = jobs.iter().map(|job| job.names).max().unwrap_or(0);
    state.grow(names);
    providers.grow_to(names);
    let names = state.len().min(providers.names());
    let mut parts: Vec<_> = state.parts(1 << WIDTH_BITS, names).zip(providers.parts(1 << WIDTH_BITS, names)).collect();
    let found: Vec<PartFound> = (par.iter_mut(&mut parts).enumerate().with_max_len(1))
        .map(|(part, (state, words))| go(&jobs, part, state, words))
        .collect();
    let ends: Vec<Place> =
        (0..).zip(&jobs).flat_map(|(job, listed)| listed.ends.iter().map(move |&at| (job, at))).collect();
    let (mut fetches, mut claims, mut suspects, mut missed) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for part in found {
        fetches.extend(part.fetches);
        claims.extend(part.claims);
        suspects.extend(part.suspects);
        missed.extend(part.missed);
    }
    par.sort_unstable(&mut fetches);
    claims.sort_unstable();
    let mut suspects: Vec<usize> = suspects.into_iter().map(|place| ends.partition_point(|&end| end < place)).collect();
    suspects.sort_unstable();
    Found { fetches, ends, claims: claims.into_iter().map(|(_, id)| id).collect(), suspects, missed }
}
