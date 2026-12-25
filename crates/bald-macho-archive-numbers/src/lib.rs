//! Dense IDs for the names that archive members define, in the order of
//! their first definitions (selection asks which of two names came first).
//!
//! Each shard finds the first definition of its own names; counting the
//! first definitions before each one then gives the same IDs as numbering
//! the names one by one, on every thread.
use anyhow::Result;
use bald_archive_providers::Symbols;
use bald_macho_load_types::ArchiveName;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

const SHARDS: usize = 64;
/// Definitions below which one thread numbers the names as fast as many.
const FEW: usize = 1 << 14;

pub struct Numbers<'a> {
    shards: Vec<FxHashMap<ArchiveName<'a>, u32>>,
    /// Every ID's name.
    pub names: Vec<ArchiveName<'a>>,
    /// Every ID's first member defining it.
    pub definers: Vec<usize>,
    /// The IDs of each member's definitions.
    pub defined: Vec<Vec<usize>>,
}

impl<'a> Numbers<'a> {
    pub fn new(par: &bald_par::Par, members: &[Symbols<ArchiveName<'a>>]) -> Result<Self> {
        // A definition's slot is its place among all of them.
        let mut starts = Vec::with_capacity(members.len());
        let mut slots = 0u32;
        for member in members {
            starts.push(slots);
            slots = u32::try_from(member.defined.len())
                .ok()
                .and_then(|count| slots.checked_add(count))
                .ok_or_else(|| anyhow::anyhow!("too many symbols in archives"))?;
        }
        let slots = slots as usize;
        if slots < FEW || rayon::current_num_threads() == 1 {
            return Ok(Self::one_by_one(members, slots));
        }
        let group = members.len().div_ceil(4 * rayon::current_num_threads()).max(1);
        let groups: Vec<Vec<Vec<(ArchiveName<'a>, u32)>>> = par
            .chunks(members, group)
            .zip(par.chunks(&starts, group))
            .map(|(members, starts)| {
                let count: usize = members.iter().map(|member| member.defined.len()).sum();
                let room = count / SHARDS;
                let mut shards: Vec<_> = (0..SHARDS).map(|_| Vec::with_capacity(room + room / 4)).collect();
                for (member, &start) in members.iter().zip(starts) {
                    for (&name, slot) in member.defined.iter().zip(start..) {
                        shards[shard(name, SHARDS)].push((name, slot));
                    }
                }
                shards
            })
            .collect();
        // Of each slot, the slot of its name's first definition.
        let firsts: Vec<AtomicU32> = par.into_iter(0..slots).map(|_| AtomicU32::new(0)).collect();
        let mut shards: Vec<FxHashMap<ArchiveName<'a>, u32>> = par
            .into_iter(0..SHARDS)
            .map(|shard| {
                let count = groups.iter().map(|group| group[shard].len()).sum();
                let mut first = FxHashMap::with_capacity_and_hasher(count, Default::default());
                for &(name, slot) in groups.iter().flat_map(|group| &group[shard]) {
                    firsts[slot as usize].store(*first.entry(name).or_insert(slot), Relaxed);
                }
                first
            })
            .collect();
        par.into_iter(groups).for_each(drop);

        let is_first = |slot: u32| firsts[slot as usize].load(Relaxed) == slot;
        let counts: Vec<u32> = par
            .iter(members)
            .zip(&starts)
            .map(|(member, &start)| (start..).take(member.defined.len()).map(|slot| u32::from(is_first(slot))).sum())
            .collect();
        let mut ids = 0;
        let bases: Vec<u32> = (counts.iter())
            .map(|count| {
                ids += count;
                ids - count
            })
            .collect();
        // Of each slot that is a first definition, its ID.
        let ranks: Vec<AtomicU32> = par.into_iter(0..slots).map(|_| AtomicU32::new(0)).collect();
        let (names, definers) = par
            .iter(members)
            .enumerate()
            .flat_map_iter(|(index, member)| {
                let mut id = bases[index];
                let ranks = &ranks;
                member.defined.iter().zip(starts[index]..).filter(move |&(_, slot)| is_first(slot)).map(
                    move |(&name, slot)| {
                        ranks[slot as usize].store(id, Relaxed);
                        id += 1;
                        (name, index)
                    },
                )
            })
            .unzip();
        let rank = |slot: u32| ranks[slot as usize].load(Relaxed);
        par.iter_mut(&mut shards).for_each(|shard| shard.values_mut().for_each(|slot| *slot = rank(*slot)));
        let defined = par
            .iter(members)
            .zip(&starts)
            .map(|(member, &start)| {
                let slots = start as usize..start as usize + member.defined.len();
                firsts[slots].iter().map(|first| rank(first.load(Relaxed)) as usize).collect()
            })
            .collect();
        Ok(Self { shards, names, definers, defined })
    }

    fn one_by_one(members: &[Symbols<ArchiveName<'a>>], definitions: usize) -> Self {
        let mut ids = FxHashMap::with_capacity_and_hasher(definitions, Default::default());
        let mut names = Vec::with_capacity(definitions);
        let mut definers = Vec::with_capacity(definitions);
        let defined = (members.iter().enumerate())
            .map(|(index, member)| {
                (member.defined.iter())
                    .map(|&name| {
                        *ids.entry(name).or_insert_with(|| {
                            names.push(name);
                            definers.push(index);
                            names.len() as u32 - 1
                        }) as usize
                    })
                    .collect()
            })
            .collect();
        Self { shards: vec![ids], names, definers, defined }
    }

    /// The ID of a name that some member defines.
    #[inline]
    pub fn id(&self, name: &ArchiveName<'_>) -> Option<usize> {
        self.shards[shard(*name, self.shards.len())].get(name).map(|&id| id as usize)
    }
}

/// The hash tables use the hash's lowest and highest bits.
#[inline]
fn shard(name: ArchiveName<'_>, shards: usize) -> usize {
    (name.raw_hash() >> 24) as usize % shards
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
    let slots = members.iter().map(|member| member.defined.len()).sum();
    assert!(slots >= FEW);
    bald_test_support_par::par(|par| {
        let one = Numbers::one_by_one(&members, slots);
        let many = Numbers::new(par, &members).unwrap();
        assert!(one.names == many.names);
        assert_eq!((one.definers.as_slice(), &one.defined), (many.definers.as_slice(), &many.defined));
        for text in &texts {
            let name = ArchiveName::new(text.as_bytes());
            assert_eq!(one.id(&name), many.id(&name));
        }
    });
}
