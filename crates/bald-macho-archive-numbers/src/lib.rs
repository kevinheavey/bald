//! Dense IDs for the names that archive members define, in the order of
//! their first definitions (selection asks which of two names came first).
//!
//! Every thread inserts into one table, which keeps the first definition of
//! each name whatever the order; counting the first definitions before each
//! one then gives the same IDs as numbering the names one by one.
pub mod table;
use anyhow::Result;
use bald_macho_load_types::ArchiveName;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};
use table::{EMPTY, Name, Slots, entry, find, insert, number};

/// Definitions below which one thread numbers the names as fast as many.
const FEW: usize = 1 << 14;
/// Definitions between those whose member `Definitions` keeps.
const BLOCK: usize = 64;

impl Name for ArchiveName<'_> {
    #[inline]
    fn hash(self) -> u64 {
        self.raw_hash()
    }
    #[inline]
    fn is(self, other: Self) -> bool {
        self == other
    }
}

/// The slots while threads insert. All ordering is relaxed: what the numbers
/// stand for was written before, and joining the threads publishes the slots.
struct Shared<'t>(&'t [AtomicU64]);

impl Slots for Shared<'_> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn load(&mut self, slot: usize) -> u64 {
        self.0[slot].load(Relaxed)
    }
    #[inline]
    fn claim(&mut self, slot: usize, new: u64) -> u64 {
        match self.0[slot].compare_exchange(EMPTY, new, Relaxed, Relaxed) {
            Ok(held) | Err(held) => held,
        }
    }
    #[inline]
    fn lower(&mut self, slot: usize, new: u64) {
        self.0[slot].fetch_min(new, Relaxed);
    }
}

/// The slots of a table that `count` names leave a free one in.
fn slots(count: usize) -> usize {
    (count + count / 16 + 1).next_power_of_two()
}

/// Every member's definitions, one after another.
struct Definitions<'m, 'a> {
    members: &'m [&'m [ArchiveName<'a>]],
    /// The place of each member's first definition, then their number.
    starts: Vec<u32>,
    /// The member of every `BLOCK`th definition.
    owners: Vec<u32>,
}

impl<'m, 'a> Definitions<'m, 'a> {
    fn new(members: &'m [&'m [ArchiveName<'a>]]) -> Result<Self> {
        let (mut starts, mut owners) = (Vec::with_capacity(members.len() + 1), Vec::new());
        let mut count = 0;
        for (index, member) in members.iter().enumerate() {
            starts.push(count as u32);
            count += member.len();
            // A slot's index must fit a `u32` as well.
            anyhow::ensure!(count < 1 << 30, "too many symbols in archives");
            owners.resize(count.div_ceil(BLOCK), index as u32);
        }
        starts.push(count as u32);
        Ok(Self { members, starts, owners })
    }

    fn count(&self) -> usize {
        self.starts[self.members.len()] as usize
    }

    fn name(&self, place: usize) -> &'m ArchiveName<'a> {
        let first = self.owners[place / BLOCK] as usize;
        let ends = &self.starts[first + 1..];
        // Only members without definitions can put the end further away.
        let near = ends.iter().take(BLOCK).position(|&end| end as usize > place);
        let member = first + near.unwrap_or_else(|| ends.partition_point(|&end| end as usize <= place));
        &self.members[member][place - self.starts[member] as usize]
    }
}

/// The IDs of each member's definitions.
pub struct Defined {
    starts: Vec<u32>,
    ids: Vec<u32>,
}

impl Defined {
    pub fn of(&self, member: usize) -> impl Iterator<Item = usize> + '_ {
        let range = self.starts[member] as usize..self.starts[member + 1] as usize;
        self.ids[range].iter().map(|&id| id as usize)
    }
}

pub struct Numbers<'a> {
    slots: Vec<u64>,
    /// Every ID's name.
    pub names: Vec<ArchiveName<'a>>,
    /// Every ID's first member defining it.
    pub definers: Vec<usize>,
    pub defined: Defined,
}

impl<'a> Numbers<'a> {
    pub fn new(par: &bald_par::Par, members: &[&[ArchiveName<'a>]]) -> Result<Self> {
        let definitions = Definitions::new(members)?;
        let count = definitions.count();
        if count < FEW || rayon::current_num_threads() == 1 {
            return Ok(Self::one_by_one(members, definitions.starts));
        }
        let table: Vec<AtomicU64> =
            par.into_iter(0..slots(count)).with_min_len(1 << 14).map(|_| AtomicU64::new(EMPTY)).collect();
        let number_at = |slot: usize| number(table[slot].load(Relaxed));
        // At first the slot of each definition's name. Each entry has one
        // writer at a time, and joining the threads publishes it.
        let ids = bytemuck::allocation::zeroed_vec::<AtomicU32>(count);
        let places = |member: usize| (definitions.starts[member] as usize..).zip(members[member]);
        par.into_iter(0..members.len()).for_each(|member| {
            for (place, &name) in places(member) {
                let slot =
                    insert(&mut Shared(&table), name.raw_hash(), place, |other| *definitions.name(other) == name);
                ids[place].store(slot as u32, Relaxed);
            }
        });
        // Each member's definitions that are the first of their names.
        let firsts = |member: usize| {
            places(member).filter_map(|(place, name)| {
                let slot = ids[place].load(Relaxed) as usize;
                (number_at(slot) == place).then_some((slot, name))
            })
        };
        let mut bases: Vec<usize> = par.into_iter(0..members.len()).map(|member| firsts(member).count()).collect();
        let mut names = 0;
        for base in &mut bases {
            names += std::mem::replace(base, names);
        }
        // The slot of each first definition gets the ID of its name. An ID is
        // no higher than the place of the first definition, so no later one
        // takes it for its own place.
        let (names, definers) = par
            .into_iter(0..members.len())
            .flat_map_iter(|member| {
                let table = &table;
                (bases[member]..).zip(firsts(member)).map(move |(id, (slot, &name))| {
                    table[slot].store(entry(name.raw_hash(), id), Relaxed);
                    (name, member)
                })
            })
            .unzip();
        par.iter(&ids).with_min_len(1 << 12).for_each(|id| {
            id.store(number_at(id.load(Relaxed) as usize) as u32, Relaxed);
        });
        let slots = table.into_iter().map(AtomicU64::into_inner).collect();
        let ids = ids.into_iter().map(AtomicU32::into_inner).collect();
        Ok(Self { slots, names, definers, defined: Defined { starts: definitions.starts, ids } })
    }

    /// The same on one thread.
    fn one_by_one(members: &[&[ArchiveName<'a>]], starts: Vec<u32>) -> Self {
        let count = starts[members.len()] as usize;
        let table::Numbered { slots, names, definers, ids } = table::number_all(members, slots(count), count);
        Self { slots, names, definers, defined: Defined { starts, ids } }
    }

    /// The ID of a name that some member defines.
    #[inline]
    pub fn id(&self, name: &ArchiveName<'_>) -> Option<usize> {
        find(&self.slots, name.raw_hash(), |id| self.names[id] == *name)
    }
}

#[test]
fn shards_number_names_as_one_pass_does() {
    let texts: Vec<String> = (0..9_000).map(|index| format!("_name{index}")).collect();
    let members: Vec<Vec<_>> = (0..700usize)
        .map(|member| (0..member % 60).map(|at| ArchiveName::new(texts[member * at * 31 % 8_000].as_bytes())).collect())
        .collect();
    let members: Vec<&[_]> = members.iter().map(Vec::as_slice).collect();
    let slots: usize = members.iter().map(|member| member.len()).sum();
    assert!(slots >= FEW);
    bald_test_support_par::par(|par| {
        let starts = Definitions::new(&members).unwrap().starts;
        let one = Numbers::one_by_one(&members, starts);
        let many = Numbers::new(par, &members).unwrap();
        assert!(one.names == many.names);
        assert_eq!(one.definers, many.definers);
        for member in 0..members.len() {
            assert!(one.defined.of(member).eq(many.defined.of(member)));
        }
        for text in &texts {
            let name = ArchiveName::new(text.as_bytes());
            assert_eq!(one.id(&name), many.id(&name));
            assert_eq!(one.id(&name), one.names.iter().position(|other| *other == name));
        }
    });
}

#[test]
fn places_beyond_members_without_definitions_have_their_names() {
    let texts: Vec<String> = (0..2_000).map(|index| format!("_name{index}")).collect();
    let mut names = texts.iter().map(|text| ArchiveName::new(text.as_bytes()));
    let mut members = Vec::new();
    for (size, empty) in [(1, 62), (1, 63), (1, 64), (1, 65), (3, 1_000), (63, 0), (1, 200), (200, 64), (1, 1), (90, 7)]
    {
        members.push(names.by_ref().take(size).collect::<Vec<_>>());
        members.resize(members.len() + empty, Vec::new());
    }
    let members: Vec<&[_]> = members.iter().map(Vec::as_slice).collect();
    let definitions = Definitions::new(&members).unwrap();
    let all: Vec<_> = members.iter().copied().flatten().collect();
    assert_eq!(definitions.count(), all.len());
    for (place, name) in all.into_iter().enumerate() {
        assert!(std::ptr::eq(definitions.name(place), name));
    }
}

#[test]
fn members_without_definitions_are_not_walked_for_every_name() {
    // Slow if every shared name walks past them.
    const COUNT: usize = 100_000;
    let texts: Vec<String> = (0..20).map(|index| format!("_name{index}")).collect();
    let shared: Vec<_> = texts.iter().map(|text| ArchiveName::new(text.as_bytes())).collect();
    let mut members = vec![&shared[..1]];
    members.resize(COUNT, &[]);
    members.resize(2 * COUNT, &shared);
    bald_test_support_par::par(|par| {
        let numbers = Numbers::new(par, &members).unwrap();
        assert!(numbers.names == shared);
        assert_eq!(numbers.definers[..2], [0, COUNT]);
    });
}
