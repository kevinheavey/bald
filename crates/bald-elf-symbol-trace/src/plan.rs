//! Which names the replay of lld's walk has to follow, found in parallel.
//!
//! The walk's order turns only on names that a live archive member defines
//! and something strongly refers to: those can pull the member in. They and
//! the traced names get numbers, and each symbol that says something about
//! one of them gets an event. A link has a few of these for each member and
//! millions of other symbols.
use crate::chronology::symbol;
use bald_input_types::LazySym;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::hash::BuildHasher;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

const SHARDS: usize = 64;
const DEFINES: u32 = 1;
/// No event, in a unit's list.
const NONE: u32 = u32::MAX;

/// What a symbol says about a numbered name.
#[derive(Clone, Copy)]
pub struct Event {
    /// Its position among its unit's global symbols.
    pub at: usize,
    pub name: usize,
    /// It defines the name; otherwise it refers to it, weakly only if the
    /// name is traced.
    pub defines: bool,
}

/// One unit's events, by symbol.
#[derive(Default)]
pub struct Events(Vec<AtomicU32>);

impl Events {
    /// The first event at or after symbol `at`.
    pub fn next(&self, at: usize) -> Option<Event> {
        let rest = self.0.get(at..)?;
        let skip = rest.iter().position(|event| event.load(Relaxed) != NONE)?;
        let event = rest[skip].load(Relaxed);
        Some(Event { at: at + skip, name: (event >> 1) as usize, defines: event & DEFINES != 0 })
    }

    pub fn from(&self, at: usize) -> impl Iterator<Item = Event> {
        std::iter::successors(self.next(at), |event| self.next(event.at + 1))
    }
}

pub struct Plan {
    /// A unit's events; for a shared library, the numbered names it defines.
    pub events: Vec<Events>,
    /// The numbered names something refers to before any input.
    pub roots: Vec<usize>,
    /// Numbers run below this. The traced names come first, in order.
    pub names: usize,
}

/// Says that a live archive member defines a name.
const PULLS: u8 = 1;
/// Says that something strongly refers to it.
const WANTED: u8 = 2;

#[derive(Clone, Copy)]
struct Use<'link> {
    name: &'link [u8],
    unit: u32,
    at: u32,
    says: u8,
    defines: bool,
}

/// `traced` are the traced names without repeats. A member that stays out of
/// the link has events for those alone.
pub fn new<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    units: &[T],
    live: &[bool],
    traced: &[&[u8]],
    roots: &[&[u8]],
) -> Plan {
    let traced: FxHashMap<&[u8], usize> = traced.iter().enumerate().map(|(number, &name)| (name, number)).collect();
    let split: Vec<(Events, Vec<Vec<Use<'link>>>)> = (par.iter(units).enumerate().with_max_len(8))
        .map(|(index, unit)| {
            let mut shards = vec![Vec::new(); SHARDS];
            let mut push = |name: &'link [u8], at: usize, says: u8, defines: bool| {
                shards[shard_of(name)].push(Use { name, unit: index as u32, at: at as u32, says, defines });
            };
            let blank = |count: usize| Events((0..count).map(|_| AtomicU32::new(NONE)).collect());
            let events = match unit.extraction_view() {
                ExtractionView::Dso(dso) => {
                    for (at, &name) in dso.defs.keys().enumerate() {
                        push(name, at, 0, true);
                    }
                    blank(dso.defs.len())
                }
                ExtractionView::Summary { syms, lazy: true, .. } if !live[index] => {
                    let mut any = false;
                    for (at, row) in syms.iter().enumerate() {
                        if traced.contains_key(row.name()) {
                            let defines = !matches!(row, LazySym::StrongUndef(_) | LazySym::WeakUndef(_));
                            push(row.name(), at, 0, defines);
                            any = true;
                        }
                    }
                    blank(if any { syms.len() } else { 0 })
                }
                view if live[index] => {
                    let pulls = if matches!(view, ExtractionView::Summary { lazy: true, .. }) { PULLS } else { 0 };
                    let mut count = 0;
                    while let Some((_, name, defines, _, strong, _)) = symbol(unit, count) {
                        let says = if defines {
                            pulls
                        } else if strong {
                            WANTED
                        } else {
                            0
                        };
                        if defines || strong || traced.contains_key(name) {
                            push(name, count, says, defines);
                        }
                        count += 1;
                    }
                    blank(count)
                }
                ExtractionView::Object(_) | ExtractionView::Summary { .. } => Events::default(),
            };
            (events, shards)
        })
        .collect();
    let (events, split): (Vec<_>, Vec<_>) = split.into_iter().unzip();
    let mut root_shards = vec![Vec::new(); SHARDS];
    for &name in roots {
        root_shards[shard_of(name)].push(name);
    }
    // Each shard numbers its names and stores their events.
    let numbered: Vec<(Vec<usize>, usize)> = (par.iter(&root_shards).enumerate().with_max_len(1))
        .map(|(shard, roots)| {
            let uses = || split.iter().flat_map(|shards| &shards[shard]);
            let mut known: FxHashMap<&[u8], u32> = FxHashMap::default();
            let mut says: Vec<u8> = Vec::new();
            let mut intern = |name, said| {
                let at = *known.entry(name).or_insert(says.len() as u32);
                if at as usize == says.len() {
                    says.push(0);
                }
                says[at as usize] |= said;
                at
            };
            let interned: Vec<u32> = uses().map(|used| intern(used.name, used.says)).collect();
            let roots: Vec<u32> = roots.iter().map(|&name| intern(name, WANTED)).collect();
            // Numbers of different shards interleave, after the traced ones.
            let mut numbers = vec![None; says.len()];
            let mut next = traced.len() + shard;
            for (&name, &at) in &known {
                numbers[at as usize] = traced.get(name).copied().or_else(|| {
                    (says[at as usize] == PULLS | WANTED).then(|| {
                        next += SHARDS;
                        next - SHARDS
                    })
                });
            }
            for (used, at) in uses().zip(interned) {
                if let Some(number) = numbers[at as usize] {
                    let event = (number as u32) << 1 | if used.defines { DEFINES } else { 0 };
                    events[used.unit as usize].0[used.at as usize].store(event, Relaxed);
                }
            }
            (roots.into_iter().filter_map(|at| numbers[at as usize]).collect(), next)
        })
        .collect();
    let names = numbered.iter().map(|(_, next)| *next).max().unwrap_or(0);
    assert!(names < (NONE >> 1) as usize, "too many names to trace");
    Plan { events, roots: numbered.into_iter().flat_map(|(roots, _)| roots).collect(), names }
}

fn shard_of(name: &[u8]) -> usize {
    (FxBuildHasher.hash_one(name) >> 32) as usize % SHARDS
}
