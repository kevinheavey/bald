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
    /// The greatest ID.
    last: usize,
}

impl Job {
    fn of(&self, part: usize) -> &[Event] {
        match self.starts.get(part..) {
            Some(&[start, end, ..]) => &self.events[start as usize..end as usize],
            _ => &[],
        }
    }
}

/// What some turns do, in order, leaving out what cannot matter as the name
/// is defined already.
struct List<'s> {
    state: &'s IdState,
    events: Vec<Event>,
    /// The place of the last thing, noted or left out.
    at: usize,
    /// The greatest ID.
    last: usize,
}

impl List<'_> {
    fn note(&mut self, id: usize, what: What) {
        self.at = self.at.saturating_add(1);
        self.last = self.last.max(id);
        if what == What::Load || what != What::End && !self.state.is_defined(id) {
            self.events.push(Event { id: id as u32, at: self.at as u32, what });
        }
    }

    fn names(&mut self, names: Names<'_>, what: What) {
        match names {
            Names::All(ids) => {
                for &id in ids {
                    self.note(id, what);
                }
            }
            Names::New(ids) => {
                for &id in ids {
                    self.note(id as usize, what);
                }
            }
        }
    }

    fn turn(&mut self, turn: &Turn<'_>, by_command_line: &[bool]) {
        if let Some(reason) = turn.reason
            && by_command_line.get(reason) == Some(&true)
        {
            self.note(reason, What::Load);
        }
        self.names(turn.defined, What::Define);
        self.names(Names::All(turn.weak), What::Define);
        self.names(turn.undefined, What::Refer);
        match turn.reason {
            Some(reason) => self.note(reason, What::Claim),
            None => self.note(0, What::End),
        }
    }

    /// List the events by the parts of the names.
    fn split(self, ends: Vec<u32>) -> Job {
        let Self { events: listed, at, last, .. } = self;
        // Then nothing noted was cut short.
        assert!(at.max(last) < u32::MAX as usize);
        let part = |event: &Event| (event.id >> WIDTH_BITS) as usize;
        let mut starts = vec![0u32; (last >> WIDTH_BITS) + 2];
        for event in &listed {
            starts[part(event) + 1] += 1;
        }
        for part in 1..starts.len() {
            starts[part] += starts[part - 1];
        }
        let mut free = starts.clone();
        let mut events = vec![Event { id: 0, at: 0, what: What::Load }; listed.len()];
        for event in listed {
            let free = &mut free[part(&event)];
            events[*free as usize] = event;
            *free += 1;
        }
        Job { events, starts, ends, last }
    }
}

/// List what `turns` do, the `at`th of all of them first, and `repeats`.
fn list(
    (at, turns): (usize, &[Turn<'_>]),
    mut repeats: &[(usize, usize)],
    state: &IdState,
    by_command_line: &[bool],
) -> Job {
    let mut list = List { state, events: Vec::new(), at: 0, last: 0 };
    let mut ends = Vec::with_capacity(turns.len());
    for (place, turn) in turns.iter().enumerate() {
        while let [(before, reason), rest @ ..] = repeats
            && *before <= at + place
        {
            list.note(*reason, What::Claim);
            repeats = rest;
        }
        list.turn(turn, by_command_line);
        ends.push(list.at as u32);
    }
    for &(_, reason) in repeats {
        list.note(reason, What::Claim);
    }
    list.split(ends)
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

/// What `turns` and `repeats` do, listed by every worker.
fn list_all(
    par: &bald_par::Par,
    state: &IdState,
    by_command_line: &[bool],
    turns: &[Turn<'_>],
    repeats: &[(usize, usize)],
) -> Vec<Job> {
    // At least one job, for `repeats` alone.
    if turns.is_empty() {
        return vec![list((0, turns), repeats, state, by_command_line)];
    }
    (par.chunks(turns, JOB).enumerate().with_max_len(1))
        .map(|(job, listed)| {
            let (start, end) = (job * JOB, job * JOB + listed.len());
            let from = if job == 0 { 0 } else { repeats.partition_point(|&(before, _)| before < start) };
            let to =
                if end == turns.len() { repeats.len() } else { repeats.partition_point(|&(before, _)| before < end) };
            list((start, listed), &repeats[from..to], state, by_command_line)
        })
        .collect()
}

/// One more than the greatest ID.
fn names_of(jobs: &[Job]) -> usize {
    assert!(jobs.len() <= u32::MAX as usize);
    let mut names = 0;
    for job in jobs {
        names = names.max(job.last + 1);
    }
    names
}

/// Every worker takes its own names. Returns what each part of them queues.
fn go_all(
    par: &bald_par::Par,
    jobs: &[Job],
    state: &mut [u8],
    (words, spilled): (&mut [u64], &[Member]),
) -> Vec<PartFound> {
    let width = 1 << WIDTH_BITS;
    let mut found: Vec<PartFound> = Vec::new();
    found.resize_with(state.len().div_ceil(width), PartFound::default);
    let states = par.chunks_mut(state, width).zip(par.chunks_mut(words, width));
    // One part at a time: those of common names have much more to do.
    let parts = states.zip(par.iter_mut(&mut found[..]).with_max_len(1));
    parts.enumerate().for_each(|(part, ((bits, words), found))| {
        *found = go(jobs, part, &mut Part::new(bits), &mut Words { words, spilled });
    });
    found
}

/// Where each turn ends.
fn ends_of(jobs: &[Job], turns: usize) -> Vec<Place> {
    let mut ends = Vec::with_capacity(turns);
    for (job, listed) in jobs.iter().enumerate() {
        for &at in &listed.ends {
            ends.push((job as u32, at));
        }
    }
    ends
}

/// What all parts queue, in order.
fn join(par: &bald_par::Par, found: Vec<PartFound>, ends: Vec<Place>) -> Found {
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

/// Take `turns`, in order, and `repeats`: queued members loaded already, each
/// with how many of `turns` go before it and the name it was queued for.
pub fn take(
    par: &bald_par::Par,
    (state, providers): (&mut IdState, &mut Providers),
    by_command_line: &[bool],
    turns: &[Turn<'_>],
    repeats: &[(usize, usize)],
) -> Found {
    let jobs = list_all(par, state, by_command_line, turns, repeats);
    let names = names_of(&jobs);
    state.grow(names);
    providers.grow_to(names);
    let names = state.len().min(providers.names());
    let found = go_all(par, &jobs, state.first(names), providers.first(names));
    join(par, found, ends_of(&jobs, turns.len()))
}
