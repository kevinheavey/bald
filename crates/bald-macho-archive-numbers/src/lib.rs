//! Dense IDs for the names that archive members define, in the order of
//! their first definitions (selection asks which of two names came first).
//!
//! Every thread inserts into one table, which keeps the first definition of
//! each name whatever the order; counting the first definitions before each
//! one then gives the same IDs as numbering the names one by one.
use anyhow::Result;
use bald_archive_providers::Symbols;
use bald_macho_load_types::ArchiveName;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Definitions below which one thread numbers the names as fast as many.
const FEW: usize = 1 << 14;
const EMPTY: u64 = u64::MAX;
/// Definitions between those whose member `Definitions` keeps.
const BLOCK: usize = 64;

/// By open addressing with linear probing, the upper half of each name's hash
/// above a number: the place of a definition while threads insert, then the
/// name's ID.
struct Table(Vec<AtomicU64>);

fn entry(hash: u64, number: usize) -> u64 {
    hash >> 32 << 32 | number as u64
}

fn number(entry: u64) -> usize {
    entry as u32 as usize
}

impl Table {
    /// A table that `count` names leave a free slot in.
    fn new(par: &bald_par::Par, count: usize) -> Self {
        let slots = (count + count / 16 + 1).next_power_of_two();
        Self(par.into_iter(0..slots).with_min_len(1 << 14).map(|_| AtomicU64::new(EMPTY)).collect())
    }

    fn next(&self, slot: usize) -> usize {
        (slot + 1) & (self.0.len() - 1)
    }

    /// The slot of `name`, which gets `place` unless it holds a lower number.
    /// `is` says whether the name with a number is `name`. All ordering is
    /// relaxed: what the numbers stand for was written before, and joining
    /// the threads publishes the slots.
    fn insert(&self, name: &ArchiveName<'_>, place: usize, is: impl Fn(usize) -> bool) -> usize {
        let hash = name.raw_hash();
        let new = entry(hash, place);
        let mut slot = hash as usize & (self.0.len() - 1);
        loop {
            let mut held = self.0[slot].load(Relaxed);
            if held == EMPTY {
                match self.0[slot].compare_exchange(EMPTY, new, Relaxed, Relaxed) {
                    Ok(_) => return slot,
                    Err(other) => held = other,
                }
            }
            if held >> 32 == hash >> 32 && is(number(held)) {
                if new < held {
                    self.0[slot].fetch_min(new, Relaxed);
                }
                return slot;
            }
            slot = self.next(slot);
        }
    }

    fn number_at(&self, slot: usize) -> usize {
        number(self.0[slot].load(Relaxed))
    }

    fn find(&self, name: &ArchiveName<'_>, is: impl Fn(usize) -> bool) -> Option<usize> {
        let hash = name.raw_hash();
        let mut slot = hash as usize & (self.0.len() - 1);
        loop {
            let held = self.0[slot].load(Relaxed);
            if held == EMPTY {
                return None;
            }
            if held >> 32 == hash >> 32 && is(number(held)) {
                return Some(number(held));
            }
            slot = self.next(slot);
        }
    }
}

/// Every member's definitions, one after another.
struct Definitions<'m, 'a> {
    members: &'m [Symbols<ArchiveName<'a>>],
    /// The place of each member's first definition, then their number.
    starts: Vec<u32>,
    /// The member of every `BLOCK`th definition.
    owners: Vec<u32>,
}

impl<'m, 'a> Definitions<'m, 'a> {
    fn new(members: &'m [Symbols<ArchiveName<'a>>]) -> Result<Self> {
        let (mut starts, mut owners) = (Vec::with_capacity(members.len() + 1), Vec::new());
        let mut count = 0;
        for (index, member) in members.iter().enumerate() {
            starts.push(count as u32);
            count += member.defined.len();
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
        let mut member = self.owners[place / BLOCK] as usize;
        while self.starts[member + 1] as usize <= place {
            member += 1;
        }
        &self.members[member].defined[place - self.starts[member] as usize]
    }
}

pub struct Numbers<'a> {
    table: Table,
    /// Every ID's name.
    pub names: Vec<ArchiveName<'a>>,
    /// Every ID's first member defining it.
    pub definers: Vec<usize>,
    /// The IDs of each member's definitions.
    pub defined: Vec<Vec<usize>>,
}

impl<'a> Numbers<'a> {
    pub fn new(par: &bald_par::Par, members: &[Symbols<ArchiveName<'a>>]) -> Result<Self> {
        let definitions = Definitions::new(members)?;
        let table = Table::new(par, definitions.count());
        if definitions.count() < FEW || rayon::current_num_threads() == 1 {
            return Ok(Self::one_by_one(members, table));
        }
        let places = |member: usize| (definitions.starts[member] as usize..).zip(&members[member].defined);
        let slots: Vec<Vec<u32>> = par
            .into_iter(0..members.len())
            .map(|member| {
                places(member)
                    .map(|(place, name)| table.insert(name, place, |other| definitions.name(other) == name) as u32)
                    .collect()
            })
            .collect();
        // Each member's definitions that are the first of their names.
        let firsts: Vec<Vec<u32>> = par
            .iter(&slots)
            .zip(&definitions.starts)
            .map(|(slots, &start)| {
                let is_first = |&at: &u32| table.number_at(slots[at as usize] as usize) == (start + at) as usize;
                (0..slots.len() as u32).filter(is_first).collect()
            })
            .collect();
        let mut ids = 0;
        let bases: Vec<usize> = (firsts.iter())
            .map(|firsts| {
                ids += firsts.len();
                ids - firsts.len()
            })
            .collect();
        // Only now that every first definition is known, its slot may get
        // the ID of its name.
        let (names, definers) = par
            .iter(&firsts)
            .enumerate()
            .flat_map_iter(|(member, firsts)| {
                let (table, slots) = (&table, &slots[member]);
                (bases[member]..).zip(firsts).map(move |(id, &at)| {
                    let name = members[member].defined[at as usize];
                    table.0[slots[at as usize] as usize].store(entry(name.raw_hash(), id), Relaxed);
                    (name, member)
                })
            })
            .unzip();
        let defined =
            par.iter(&slots).map(|slots| slots.iter().map(|&slot| table.number_at(slot as usize)).collect()).collect();
        Ok(Self { table, names, definers, defined })
    }

    fn one_by_one(members: &[Symbols<ArchiveName<'a>>], table: Table) -> Self {
        let (mut names, mut definers) = (Vec::<ArchiveName<'a>>::new(), Vec::new());
        let defined = (members.iter().enumerate())
            .map(|(index, member)| {
                (member.defined.iter())
                    .map(|name| {
                        let next = names.len();
                        let id = table.number_at(table.insert(name, next, |id| names[id] == *name));
                        if id == next {
                            names.push(*name);
                            definers.push(index);
                        }
                        id
                    })
                    .collect()
            })
            .collect();
        Self { table, names, definers, defined }
    }

    /// The ID of a name that some member defines.
    #[inline]
    pub fn id(&self, name: &ArchiveName<'_>) -> Option<usize> {
        self.table.find(name, |id| self.names[id] == *name)
    }
}

#[test]
fn shards_number_names_as_one_pass_does() {
    let texts: Vec<String> = (0..9_000).map(|index| format!("_name{index}")).collect();
    let members: Vec<_> = (0..700usize)
        .map(|member| Symbols {
            defined: (0..member % 60).map(|at| ArchiveName::new(texts[member * at * 31 % 8_000].as_bytes())).collect(),
            undefined: Vec::new(),
        })
        .collect();
    let slots: usize = members.iter().map(|member| member.defined.len()).sum();
    assert!(slots >= FEW);
    bald_test_support_par::par(|par| {
        let one = Numbers::one_by_one(&members, Table::new(par, slots));
        let many = Numbers::new(par, &members).unwrap();
        assert!(one.names == many.names);
        assert_eq!((one.definers.as_slice(), &one.defined), (many.definers.as_slice(), &many.defined));
        for text in &texts {
            let name = ArchiveName::new(text.as_bytes());
            assert_eq!(one.id(&name), many.id(&name));
            assert_eq!(one.id(&name), one.names.iter().position(|other| *other == name));
        }
    });
}
