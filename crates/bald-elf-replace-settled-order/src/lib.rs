//! Whether the inputs whose place in the link orders its initializers surely keep their order.
//!
//! An archive's member loads when the link comes to the archive, or later. It loads then if an object ahead of the archive
//! asks for a name that only the member defines, or if a member that surely loads by then does. Two such members of
//! different archives are in the order of their archives, whatever an edit does to the time at which others load.
//! (Other checks see to it that no member goes, and that one the edit loads is among the changed objects.)
use bald_elf_replace::Changed;
use bald_elf_replace_demand::archive::strong_reference;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_replace_places::Scripts;
use bald_elf_types::STB_LOCAL;
use bald_input_name::name_confirm;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// What a record says of a name that it does not only refer to.
const OTHER: u32 =
    1 << 20 | GsymMeta::GROUPED_DEFINITION | GsymMeta::REPLACE_FULL_LINK | GsymMeta::PLUGIN_IR_DEFINITION;

/// When a member surely loads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Loads {
    Unknown,
    /// Before the link leaves the archive.
    Within,
    /// As soon as the link comes to the member, as what is ahead of the archive asks for it.
    First,
}

/// Whether the inputs `ordered` (paths), which have a part in an ordered section, surely have the order they had. `eager`
/// has the places of the objects that the command line names outright.
pub fn kept<'k>(
    par: &bald_par::Par,
    (shelf, changed): (&Shelf<'_, '_, '_>, &[Changed<'_>]),
    ordered: impl Iterator<Item = &'k str>,
    eager: &FxHashMap<String, usize>,
) -> Result<bool, String> {
    let keys: FxHashSet<String> = ordered.map(stable).collect();
    let (outright, asked): (Vec<&String>, Vec<&String>) = keys.iter().partition(|key| eager.contains_key(*key));
    if asked.is_empty() {
        return Ok(true);
    }
    // Whether an object behind this place is ordered, or may be: one without a global name has no record. (The last one
    // of the C library has no initializers.)
    let none_behind = |at: usize| {
        let behind = |key: &String| eager.get(key).is_some_and(|&there| there > at);
        let recorded = |key: &String| shelf.loaded.index.contains_key(key.as_bytes());
        let unknown = |key: &&String| behind(key) && key.ends_with(".o") && !key.ends_with("/crtn.o") && !recorded(key);
        !outright.iter().any(|key| behind(key)) && !eager.keys().any(|key| unknown(&key))
    };
    if let [only] = asked[..]
        && archive_of(only).and_then(|archive| shelf.place(archive)).is_some_and(none_behind)
    {
        return Ok(true);
    }
    let members = loads(par, shelf, changed, eager)?;
    // Members of one archive load in the archive's order if each loads first. An edit can reorder an archive.
    let files = shelf.others.changes.files.iter().map(|file| stable(&file.path));
    let rebuilt: FxHashSet<String> =
        files.chain(changed.iter().filter_map(|c| archive_of(&c.key).map(str::to_owned))).collect();
    let mut of: FxHashMap<(usize, &str), Vec<Loads>> = FxHashMap::default();
    for key in asked {
        let Some((&(at, loads), archive)) = members.get(key).zip(archive_of(key)) else { return Ok(false) };
        of.entry((at, archive)).or_default().push(loads);
    }
    let last = of.keys().map(|&(at, _)| at).max();
    Ok(of.iter().all(|(&(at, archive), members)| match members[..] {
        [one] => one >= Loads::Within || Some(at) == last && none_behind(at),
        _ => members.iter().all(|&loads| loads == Loads::First) && !rebuilt.contains(archive),
    }))
}

/// Those of `members` (paths) that surely load before the link leaves their archive.
pub fn settled<'m>(
    par: &bald_par::Par,
    (shelf, changed): (&Shelf<'_, '_, '_>, &[Changed<'_>]),
    members: &[&'m str],
    eager: &FxHashMap<String, usize>,
) -> Result<FxHashSet<&'m str>, String> {
    if members.is_empty() {
        return Ok(FxHashSet::default());
    }
    let loads = loads(par, shelf, changed, eager)?;
    let sure = |path: &&&str| loads.get(&stable(path)).is_some_and(|&(_, loads)| loads >= Loads::Within);
    Ok(members.iter().filter(sure).copied().collect())
}

/// The members that the link loaded, each with the place of its archive, by their stable keys.
fn loads(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    eager: &FxHashMap<String, usize>,
) -> Result<FxHashMap<String, (usize, Loads)>, String> {
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let edited: FxHashSet<&str> = changed.iter().map(|c| c.key.as_str()).collect();
    let placed = shelf.state.iter().flat_map(|state| &state.objects);
    let placed: Vec<Input> = placed
        .map(|object| {
            let defined = object.names.iter().map(|name| &name.name).chain(&object.spare);
            let asks = bald_elf_replace_demand::strong_requests(object).map(hash).collect();
            Input { key: object.key.clone(), asks, defines: defined.map(|name| hash(name)).collect() }
        })
        .collect();
    let newer: FxHashSet<&str> = placed.iter().map(|input| input.key.as_str()).collect();
    let recorded: Vec<_> = shelf.loaded.index.iter().collect();
    let mut inputs: Vec<Input> = (par.iter(&recorded))
        .filter_map(|(key, entry)| {
            let key = stable(std::str::from_utf8(key).ok()?);
            let mut input = Input { key, asks: Vec::new(), defines: entry.sig().iter().map(|m| m.c).collect() };
            for m in entry.meta() {
                if strong_reference(m) {
                    input.asks.push(m.c);
                } else if m.flags & OTHER != 0 {
                    input.defines.push(m.c);
                }
            }
            (entry.nsyms != 0 && !newer.contains(input.key.as_str())).then_some(input)
        })
        .collect();
    inputs.extend(placed);
    // What an edited object asks for does not count, and what it defines, or did, may be there or not.
    let mut unsure: FxHashSet<u64> = FxHashSet::default();
    for c in changed {
        let globals = c.object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL);
        let defined = globals.filter(|(_, symbol)| symbol.shndx != 0).map(|(i, _)| c.object.symbol_name(i));
        unsure.extend(defined.chain(c.old.globals.keys().map(Vec::as_slice)).map(hash));
    }
    // The places: an object's, or that of a member's archive if the link goes through it only once.
    let scripts = Scripts::read(par, shelf)?;
    let mut archives: FxHashMap<&str, Option<usize>> = FxHashMap::default();
    let places: Vec<Option<usize>> = (inputs.iter())
        .map(|input| match archive_of(&input.key) {
            Some(archive) => *archives.entry(archive).or_insert_with(|| scripts.once(archive)),
            None => eager.get(&input.key).copied(),
        })
        .collect();
    unsure.extend(shelf.library_names(par, hash)?);
    // Those of an edited input may be there or not, too.
    let edits: Vec<bool> = inputs.iter().map(|input| edited.contains(input.key.as_str())).collect();
    let definers = Definers::new(par, &inputs, |i, name| edits[i] || unsure.contains(&name));
    // Which members each input surely has loaded, and when. (On every core: a Rust link asks for a million names.)
    let member: Vec<bool> = inputs.iter().map(|input| archive_of(&input.key).is_some()).collect();
    let loaded_by = |asker: usize| -> Vec<(usize, Loads)> {
        let Some(from) = places[asker].filter(|_| !edits[asker]) else { return Vec::new() };
        let found = inputs[asker].asks.iter().filter_map(|&name| {
            let of = definers.only(name).filter(|&of| member[of])?;
            match from.cmp(&places[of]?) {
                std::cmp::Ordering::Less => Some((of, Loads::First)),
                std::cmp::Ordering::Equal => Some((of, Loads::Within)),
                std::cmp::Ordering::Greater => None,
            }
        });
        let mut found: Vec<_> = found.collect();
        found.sort_unstable();
        found.dedup();
        found
    };
    let loaded_by: Vec<Vec<(usize, Loads)>> = par.into_iter(0..inputs.len()).map(loaded_by).collect();
    let mut loads = vec![Loads::Unknown; inputs.len()];
    let mut next: Vec<usize> = (0..inputs.len()).filter(|&i| !member[i] && places[i].is_some()).collect();
    while let Some(asker) = next.pop() {
        for &(member, found) in &loaded_by[asker] {
            if loads[member] == Loads::Unknown {
                next.push(member);
            }
            loads[member] = loads[member].max(found);
        }
    }
    let members = inputs.into_iter().zip(places).zip(loads);
    let members = members.filter(|((input, _), _)| archive_of(&input.key).is_some());
    Ok(members.filter_map(|((input, place), loads)| Some((input.key, (place?, loads)))).collect())
}

/// Which input defines each name, by its hash, if surely only one does.
struct Definers(Vec<FxHashMap<u64, Option<usize>>>);

impl Definers {
    const SHARDS: usize = 64;

    fn shard(name: u64) -> usize {
        (name >> 32) as usize % Self::SHARDS
    }

    /// `unsure`: whether what an input defines may not be there, or something else may define the name.
    fn new(par: &bald_par::Par, inputs: &[Input], unsure: impl Fn(usize, u64) -> bool + Sync) -> Self {
        // Each run of inputs sorts what it defines by shard, and then each shard is filled from all runs in order.
        const RUN: usize = 256;
        let runs: Vec<Vec<Vec<(u64, usize)>>> = (par.chunks(inputs, RUN).enumerate())
            .map(|(run, inputs)| {
                let mut shards = vec![Vec::new(); Self::SHARDS];
                for (i, input) in inputs.iter().enumerate() {
                    input.defines.iter().for_each(|&name| shards[Self::shard(name)].push((name, run * RUN + i)));
                }
                shards
            })
            .collect();
        let fill = |shard: usize| {
            let mut of: FxHashMap<u64, Option<usize>> = FxHashMap::default();
            for &(name, input) in runs.iter().flat_map(|run| &run[shard]) {
                let only = (!unsure(input, name)).then_some(input);
                of.entry(name).and_modify(|known| *known = known.filter(|&known| Some(known) == only)).or_insert(only);
            }
            of
        };
        Self(par.into_iter(0..Self::SHARDS).map(fill).collect())
    }

    fn only(&self, name: u64) -> Option<usize> {
        self.0[Self::shard(name)].get(&name).copied().flatten()
    }
}

/// An input of the link: the hashes of the names that it asks for strongly, and of those that it defines.
struct Input {
    key: String,
    asks: Vec<u64>,
    defines: Vec<u64>,
}

/// The archive of a member's cache key, `archive(member)`.
fn archive_of(name: &str) -> Option<&str> {
    name.strip_suffix(')').and_then(|name| name.split_once('(')).map(|(archive, _)| archive)
}
