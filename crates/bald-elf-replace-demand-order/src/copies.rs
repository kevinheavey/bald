//! The inputs that an edit can have the link load sooner or later, and what follows for the weak definitions of one name in
//! several inputs, of which the link keeps the one that it loads first.
use super::Key;
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_kept_loaded::Edited;
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_same_copies as same;
use bald_elf_replace_unloaded::Side;
use bald_elf_types::{STB_LOCAL, STB_WEAK};
use bald_input_cache_format::EntryView;
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const WEAK: u32 = 1 << 19;
const DEFINED: u32 = 1 << 20;

fn key_of(m: &GsymMeta) -> Key {
    (m.len, m.h, m.c)
}

/// The names of a set by one hash, with a bit of each, which rules most others out. (Two names with the same hash can only
/// have more inputs looked at.)
struct Names(FxHashSet<u64>, u64);

impl Names {
    fn new(names: FxHashSet<u64>) -> Self {
        let bits = names.iter().fold(0, |bits, name| bits | 1 << (name % 64));
        Self(names, bits)
    }
    fn has(&self, name: &Key) -> bool {
        self.1 >> (name.2 % 64) & 1 != 0 && self.0.contains(&name.2)
    }
}

/// What an input asks for strongly now, and what it defines, with whether weakly.
type Now = (Vec<Key>, Vec<(Key, bool)>);

/// An input that is in the link: what its record says, unless it changed since.
struct Input<'a> {
    path: &'a str,
    entry: Option<&'a EntryView<'a>>,
    /// If the record does not say it.
    now: Option<Now>,
    asked: bool,
}

impl Input<'_> {
    fn defines(&self, mut names: impl FnMut(&Key, bool) -> bool) -> bool {
        match (&self.now, self.entry) {
            (Some((_, defined)), _) => defined.iter().any(|(name, weak)| names(name, *weak)),
            (None, Some(entry)) => {
                let mut defined = entry.meta().iter().filter(|m| m.flags & DEFINED != 0);
                defined.any(|m| names(&key_of(m), m.flags & WEAK != 0))
            }
            (None, None) => false,
        }
    }
    /// Pass on the hash of each name that it asks for strongly.
    fn asks(&self, note: &mut dyn FnMut(u64)) {
        match (&self.now, self.entry) {
            (Some((asks, _)), _) => asks.iter().for_each(|name| note(name.2)),
            (None, Some(entry)) => {
                let strong = |m: &&GsymMeta| m.flags & (WEAK | DEFINED | GsymMeta::REPLACE_FULL_LINK) == 0;
                entry.meta().iter().filter(strong).for_each(|m| note(m.c));
            }
            (None, None) => {}
        }
    }
}

/// The inputs of the link, and which of them can load at another time than they did.
pub(super) struct Shifted<'a> {
    inputs: Vec<Input<'a>>,
    moving: Vec<bool>,
}

impl<'a> Shifted<'a> {
    /// `differing` are the names that are asked for otherwise, or defined. An input that is loaded when asked (not in
    /// `eager`) and defines one can be loaded sooner or later, and so can each one that it asks for.
    pub(super) fn find(
        par: &bald_par::Par,
        recorded: &[(&'a &'a [u8], &'a EntryView<'a>)],
        (shelf, changed): (&'a Shelf<'_, '_, '_>, &'a [Changed<'_>]),
        (current, differing): (&FxHashMap<&str, Edited>, FxHashSet<Key>),
        eager: &FxHashMap<String, usize>,
    ) -> Self {
        let key = |name: &[u8]| name_key(shelf.keys, name);
        let mut inputs: Vec<Input<'a>> = Vec::new();
        for c in changed.iter().filter(|c| current.contains_key(&*c.key)) {
            let globals = c.object.symbols.iter().enumerate();
            let defined = globals.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section());
            let defined = defined.map(|(i, symbol)| (key(c.object.symbol_name(i)), symbol.binding() == STB_WEAK));
            let now = Some((current[&*c.key].asks.clone(), defined.collect()));
            inputs.push(Input { path: &c.key, entry: None, now, asked: !eager.contains_key(&c.key) });
        }
        for object in shelf.state.iter().flat_map(|state| &state.objects).filter(|o| !current.contains_key(&*o.key)) {
            // (Whether a definition that lost was weak is not told. A strong one does not lose.)
            let spare = object.spare.iter().map(|name| (key(name), true));
            let defines = object.names.iter().map(|name| (key(&name.name), name.weak)).chain(spare).collect();
            let now = Some((bald_elf_replace_demand::strong_requests(object).map(key).collect(), defines));
            inputs.push(Input { path: &object.key, entry: None, now, asked: !eager.contains_key(&object.key) });
        }
        let known: FxHashSet<&str> = inputs.iter().map(|input| input.path).collect();
        let unchanged: Vec<Input<'a>> = (par.iter(recorded))
            .filter_map(|&(&path, entry)| {
                let path = std::str::from_utf8(path).ok()?;
                let key = stable(path);
                let asked = !eager.contains_key(&key);
                (!known.contains(key.as_str())).then_some(Input { path, entry: Some(entry), now: None, asked })
            })
            .collect();
        inputs.extend(unchanged);
        let mut moving = vec![false; inputs.len()];
        let first = Names::new(differing.into_iter().map(|name| name.2).collect());
        let next =
            |(i, input): (usize, &Input<'_>)| (input.asked && input.defines(|name, _| first.has(name))).then_some(i);
        let mut next: Vec<usize> = par.iter(&inputs).enumerate().filter_map(next).collect();
        if next.is_empty() {
            return Self { inputs, moving };
        }
        next.iter().for_each(|&i| moving[i] = true);
        // Which inputs that are loaded when asked define each name, in shards, each sorted.
        const SHARDS: u64 = 64;
        let runs: Vec<Vec<Vec<(u64, usize)>>> = (par.chunks(&inputs, 256).enumerate())
            .map(|(run, some)| {
                let mut shards = vec![Vec::new(); SHARDS as usize];
                for (i, input) in some.iter().enumerate().filter(|(_, input)| input.asked) {
                    input.defines(|name, _| {
                        shards[(name.2 % SHARDS) as usize].push((name.2, run * 256 + i));
                        false
                    });
                }
                shards
            })
            .collect();
        // In each shard, where the inputs that define a name are among all of its.
        type Shard = (Vec<(u64, usize)>, FxHashMap<u64, usize>);
        let gather = |shard: usize| -> Shard {
            let mut all: Vec<(u64, usize)> = runs.iter().flat_map(|run| &run[shard]).copied().collect();
            all.sort_unstable();
            let mut first: FxHashMap<u64, usize> = FxHashMap::default();
            for (at, &(name, _)) in all.iter().enumerate() {
                first.entry(name).or_insert(at);
            }
            (all, first)
        };
        let definers: Vec<Shard> = par.into_iter(0..SHARDS as usize).map(gather).collect();
        // From those found last to those that they ask for, until none is new. An edit of a crate that much depends on
        // reaches most members.
        while !next.is_empty() {
            let asks = |&input: &usize| {
                let mut more: Vec<usize> = Vec::new();
                inputs[input].asks(&mut |name| {
                    let (all, first) = &definers[(name % SHARDS) as usize];
                    let of = first.get(&name).map_or(&[][..], |&at| &all[at..]);
                    let of = of.iter().take_while(|&&(other, _)| other == name).map(|&(_, definer)| definer);
                    more.extend(of.filter(|&definer| !moving[definer]));
                });
                more.sort_unstable();
                more.dedup();
                more
            };
            let found: Vec<usize> = par.iter(&next).flat_map_iter(asks).collect();
            next = found.into_iter().filter(|&definer| !std::mem::replace(&mut moving[definer], true)).collect();
        }
        Self { inputs, moving }
    }

    /// The names of those inputs, for the check that no other member loads.
    pub(super) fn names<'s>(&'s self) -> impl Fn(Side, &mut dyn FnMut(u64)) + 's {
        move |side, note| {
            for (input, &moves) in self.inputs.iter().zip(&self.moving) {
                match side {
                    Side::Asks if !moves => {}
                    Side::Asks | Side::AllAsks => input.asks(note),
                    Side::Defines if moves => {
                        input.defines(|name, _| {
                            note(name.2);
                            false
                        });
                    }
                    Side::Defines => {}
                }
            }
        }
    }
}

/// Whether the edit can have the link keep another definition of a name than it did, and that is not the same. A weak
/// definition of an input that can load at another time can come before another input's then. A member
/// that was loaded for that name may not be loaded at all then.
pub(super) fn contested(
    par: &bald_par::Par,
    Shifted { inputs, moving }: &Shifted<'_>,
    (shelf, changed): (&Shelf<'_, '_, '_>, &[Changed<'_>]),
    ahead: impl Fn(&str) -> bool + Sync,
) -> Result<bool, String> {
    let key = |name: &[u8]| name_key(shelf.keys, name);
    // What they define and another input defines too. The copies count if none is strong, nor of an object ahead of the archives.
    let collect = |input: &Input<'_>, names: &mut dyn FnMut(&Key, bool)| {
        input.defines(|name, weak| {
            names(name, weak);
            false
        });
    };
    let mut open: FxHashSet<u64> = FxHashSet::default();
    for (input, _) in inputs.iter().zip(moving).filter(|(_, moves)| **moves) {
        collect(input, &mut |name, _| {
            open.insert(name.2);
        });
    }
    if open.is_empty() {
        return Ok(false);
    }
    let open = Names::new(open);
    let holds = |(i, input): (usize, &Input<'_>)| {
        let (mut held, first) = (Vec::new(), std::cell::LazyCell::new(|| ahead(input.path)));
        collect(input, &mut |name, weak| {
            if open.has(name) {
                held.push((*name, !weak || *first, i));
            }
        });
        held
    };
    let mut held: Vec<(Key, bool, usize)> = par.iter(inputs).enumerate().flat_map_iter(holds).collect();
    par.sort_unstable(&mut held);
    // The one of several members that comes first can keep the others out, if something asks for the name.
    let lazily = |of: &&[(Key, bool, usize)]| {
        let settled = of.iter().any(|&(_, wins, i)| wins && !inputs[i].asked);
        !settled && of.iter().filter(|&&(.., i)| inputs[i].asked).count() > 1
    };
    let mut risky: FxHashSet<u64> = held.chunk_by(|a, b| a.0 == b.0).filter(lazily).map(|of| of[0].0.2).collect();
    if !risky.is_empty() {
        let mut asked: FxHashSet<u64> = FxHashSet::default();
        inputs.iter().for_each(|input| {
            input.asks(&mut |name| {
                if risky.contains(&name) {
                    asked.insert(name);
                }
            });
        });
        risky = asked;
    }
    if !risky.is_empty() && !bald_elf_replace_still_loaded::all(par, shelf, changed, &risky) {
        return Ok(true);
    }
    let contested = held.chunk_by(|a, b| a.0 == b.0).filter(|of| of.len() > 1 && !of.iter().any(|&(_, wins, _)| wins));
    let contested: Vec<(Key, usize)> = contested.flatten().map(|&(name, _, i)| (name, i)).collect();
    if contested.is_empty() {
        return Ok(false);
    }
    let read: FxHashSet<usize> = contested.iter().map(|&(_, i)| i).collect();
    // (Reading more costs as much as the full link.)
    if read.len() > 64 {
        return Ok(true);
    }
    let names: FxHashSet<Key> = contested.iter().map(|&(name, _)| name).collect();
    let mut copies: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    let mut objects: Vec<Object<'_>> = Vec::new();
    let mut paths: Vec<usize> = read.into_iter().collect();
    paths.sort_unstable();
    for path in paths.iter().map(|&i| inputs[i].path) {
        let edited = changed.iter().find(|c| c.key == path).map(|c| c.object.elf.data);
        let data = edited.or_else(|| shelf.object(path)).ok_or_else(|| format!("{path} is unreadable"))?;
        objects.push(Object::parse_in(par, data, &shelf.copies)?);
    }
    for (k, object) in objects.iter().enumerate() {
        for (i, symbol) in object.symbols.iter().enumerate() {
            let name = object.symbol_name(i);
            if symbol.binding() != STB_LOCAL && symbol.in_section() && names.contains(&key(name)) {
                copies.entry(name).or_default().push(k);
            }
        }
    }
    let readers: Vec<_> = objects.iter().map(same::Copies::of).collect();
    let differ = |(name, of): (&&[u8], &Vec<usize>)| {
        of[1..].iter().any(|&k| !same::definition(par, &readers[of[0]], &readers[k], name))
    };
    Ok(copies.iter().any(differ))
}
