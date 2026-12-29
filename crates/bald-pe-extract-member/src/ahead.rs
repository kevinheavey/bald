//! Members read ahead, made ready to load.
//!
//! The walk takes members one at a time, tens of thousands in a large link.
//! Everything about one that does not depend on the walk's order is worked
//! out here, by every worker: its names' IDs, its queue entry, and which of
//! its names the walk has not come across.
use crate::{Caches, Inputs, QueueLoad, set_origin};
use anyhow::Result;
use bald_archive_extract::Frontier;
use bald_coff_archive::ShortImport;
use bald_coff_directive_option::DirectiveOption;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_fresh::Fresh;
use bald_pe_extract_queue::Loaded;
use bald_pe_extract_steps::Parsed;
use bald_pe_extract_types::{ArchiveSymbols, MemberKey, ParsedCoff, PlannedSymbols};
use bald_pe_extract_walk::WalkMut;
use bald_pe_thin_ahead::{ThinMember, ThinMembers};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::sync::Arc;

/// Fewer members than this are loaded one by one.
pub const MIN_MEMBERS: usize = 64;

/// Makes an object's queue entry, given what finds a name's ID.
pub type MakeEntry<'e, 'a> =
    dyn Fn(&ParsedCoff<'a>, &Arc<ArchiveSymbols>, &mut dyn FnMut(&[u8]) -> usize) -> Parsed + Sync + 'e;

/// A member parsed ahead, its symbols until they are taken, its file if it
/// has its own, and the length of its archive's name in its own.
pub(crate) struct Member<'a> {
    pub key: MemberKey,
    pub object: ParsedCoff<'a>,
    pub planned: Option<PlannedSymbols<'a>>,
    pub thin: Option<ThinMember<'a>>,
    pub length: u32,
}

/// What the caches keep of a member made ready.
type Made<'a> = (MemberKey, ParsedCoff<'a>, Arc<ArchiveSymbols>);

struct Ready<'a> {
    key: MemberKey,
    object: ParsedCoff<'a>,
    entry: Arc<Parsed>,
    fresh: Fresh,
    thin: Option<ThinMember<'a>>,
}

/// What one walk read ahead: a later one has come across other names.
#[derive(Default)]
pub struct Ahead<'a> {
    pub(crate) parsed: Vec<Member<'a>>,
    /// The members ready to load, and the place of each: empty once loaded.
    ready: Vec<bald_par::Mutex<Option<Ready<'a>>>>,
    places: FxHashMap<(usize, u64), usize>,
    /// Objects to classify while the walk goes on (`classify_ahead`).
    pub behind: Vec<ParsedCoff<'a>>,
    /// Those to add to them once members were read ahead: until then every
    /// worker is busy.
    waiting: Vec<ParsedCoff<'a>>,
}

impl<'a> Ahead<'a> {
    /// Classify `objects` too, but for those already, once members are read.
    pub fn wait_for(&mut self, par: &bald_par::Par, objects: &[ParsedCoff<'a>]) {
        let new = par.iter(objects).with_min_len(256).filter(|object| object.ahead.is_empty()).cloned();
        self.waiting.append(&mut new.collect());
    }

    /// The walk is over: keep the files of those it did not load, which a
    /// later one may.
    pub fn finish(&mut self, thin: &mut ThinMembers<'a>) {
        for ready in self.ready.drain(..).filter_map(bald_par::Mutex::into_inner) {
            if let Some(file) = ready.thin {
                thin.adopt(ready.key.location(), file);
            }
        }
        self.places.clear();
    }
}

/// The names of `object` that its queue entry and weak aliases need IDs for.
fn asked<'o>(object: &'o ParsedCoff<'_>, symbols: &'o ArchiveSymbols) -> impl Iterator<Item = &'o [u8]> {
    let weak = symbols.weak_indices.iter().map(|&index| object.symbol_name(&object.symbols.at(index)));
    let alternates = symbols.alternate_names.then(|| object.directive_values(DirectiveOption::AlternateName));
    let sides = alternates.into_iter().flatten().filter_map(|value| {
        let equal = value.iter().position(|&byte| byte == b'=')?;
        Some([&value[..equal], &value[equal + 1..]])
    });
    weak.chain(sides.flatten())
}

/// Give the names that `objects`' queue entries need, with [`MakeEntry`], IDs.
pub fn intern_asked<'a>(
    par: &bald_par::Par,
    objects: &[ParsedCoff<'a>],
    symbols: &[Arc<ArchiveSymbols>],
    names: &mut ArchiveNames<'a>,
) {
    let known = &*names;
    let missing: Vec<Vec<u8>> = (par.iter(objects).zip(symbols))
        .flat_map_iter(|(object, symbols)| {
            asked(object, symbols).filter(|name| known.lookup(name).is_none()).map(<[u8]>::to_vec)
        })
        .collect();
    for name in missing {
        names.intern_owned(name);
    }
}

/// Make the members parsed ahead ready, for the walk now at `frontier`.
pub(crate) fn prepare<'a>(
    par: &bald_par::Par,
    caches: &mut Caches<'_, '_, 'a>,
    entry: &MakeEntry<'_, 'a>,
    frontier: &Frontier<'_>,
) -> Result<()> {
    let parsed = std::mem::take(&mut caches.ahead.parsed);
    if parsed.is_empty() {
        return Ok(());
    }
    // Most names have IDs by now.
    let known = &*caches.names;
    let missing: Vec<Cow<'a, [u8]>> = par
        .iter(&parsed)
        .filter_map(|member| Some((&member.object, member.planned.as_ref()?)))
        .flat_map_iter(|(object, planned)| {
            let asked = asked(object, planned.symbols());
            let asked = asked.filter(|name| known.lookup(name).is_none()).map(|name| Cow::Owned(name.to_vec()));
            planned.unknown_names().cloned().chain(asked)
        })
        .collect();
    caches.names.intern_all(par, missing);
    let known = &*caches.names;
    let id = |name: &[u8]| known.lookup(name).expect("its names were interned above");
    let ready: Vec<Result<(Made<'a>, bald_par::Mutex<Option<Ready<'a>>>)>> = par
        .into_iter(parsed)
        .filter_map(|member| Some((member.planned?, member.key, member.object, member.thin, member.length)))
        .map(|(planned, key, mut object, thin, length)| {
            set_origin(&mut object, length, u32::try_from(key.location().0)?, None)?;
            let symbols = planned
                .finish(&object, known.table(), |_, key| known.lookup_key(key).expect("its names were interned above"));
            if !symbols.weak_indices.is_empty() {
                let weak = symbols.weak_indices.iter().map(|&index| id(object.symbol_name(&object.symbols.at(index))));
                symbols.weak_ids.get_or_init(|| weak.collect());
            }
            let symbols = Arc::new(symbols);
            let entry = Arc::new(entry(&object, &symbols, &mut |name| id(name)));
            let fresh = Fresh::after(frontier, &symbols);
            let shared = (key, object.clone(), symbols);
            Ok((shared, bald_par::Mutex::new(Some(Ready { key, object, entry, fresh, thin }))))
        })
        .collect();
    let (shared, mut ready): (Vec<_>, Vec<_>) = ready.into_iter().collect::<Result<Vec<_>>>()?.into_iter().unzip();
    let Caches { objects, symbols, ahead, .. } = caches;
    let first = ahead.ready.len();
    ahead.ready.append(&mut ready);
    // Tens of thousands of members, each table's by itself.
    let mut places = || {
        ahead.places.reserve(shared.len());
        ahead.places.extend(shared.iter().map(|(key, ..)| key.location()).zip(first..));
    };
    let ((), ((), ())) = par.join(
        |_| places(),
        |par| {
            par.join(
                |_| objects.extend(shared.iter().map(|(key, object, ..)| (key.object_key(), object.clone()))),
                |_| shared.iter().for_each(|(key, .., made)| symbols.insert(key.object_key(), made.clone())),
            )
        },
    );
    ahead.behind.append(&mut ahead.waiting);
    ahead.behind.extend(shared.into_iter().map(|(_, object, ..)| object));
    Ok(())
}

/// Load `loc` for the name `reason` if it is ready, as [`crate::load`] would.
pub(crate) fn take<'a>(
    walk: &mut WalkMut<'_, 'a>,
    (inputs, caches): (&Inputs<'_, 'a>, &mut Caches<'_, '_, 'a>),
    loc: (usize, u64),
    reason: usize,
) -> Option<QueueLoad> {
    if walk.members.contains(&loc) {
        return None;
    }
    let place = *caches.ahead.places.get(&loc)?;
    let Ready { key, object, entry, fresh, thin } = caches.ahead.ready[place].get_mut().take()?;
    walk.claims.insert(reason);
    walk.members.insert(loc);
    caches.lto.thin.select(thin.map(|thin| (loc, thin)), &inputs.context.dependency_ledger());
    walk.locs.push(Some(key));
    walk.summaries.push(entry.symbols.clone());
    walk.objects.push(object);
    walk.replay.insert(loc, entry.clone());
    Some(QueueLoad::LoadedObject(entry, Some(fresh)))
}

/// Load the first of `members`, each with the name it is for, as
/// [`crate::queue_load`] would one after another: those loaded before,
/// ready and short imports, up to one that has anti-dependencies or that `stop` holds for.
pub(crate) fn take_run<'a>(
    par: &bald_par::Par,
    walk: &mut WalkMut<'_, 'a>,
    (inputs, caches): (&Inputs<'_, 'a>, &mut Caches<'_, '_, 'a>),
    members: &[((usize, u64), usize)],
    stop: impl Fn(&Parsed) -> bool + Sync,
) -> Vec<Loaded> {
    /// A member loaded before, or one's place among those ready.
    enum Found {
        Before(Arc<Parsed>),
        Ready(usize),
        Import(ShortImport, [Option<usize>; 2]),
    }
    /// What a member adds to the walk's lists.
    enum New<'a> {
        Nothing,
        Object(MemberKey, Arc<ArchiveSymbols>, ParsedCoff<'a>, Option<ThinMember<'a>>),
        Import(ShortImport, [Option<usize>; 2]),
    }
    let (replay, loaded, ahead, names) = (&*walk.replay, &*walk.members, &caches.ahead, &*caches.names);
    let (archives, paths) = (inputs.archives, inputs.paths);
    let plain = !inputs.gnu_mode && !inputs.arm64ec && !inputs.context.verbose();
    let find = |&(loc, _): &((usize, u64), usize)| {
        let halts = |parsed: &Parsed| !parsed.anti_dependencies.is_empty() || stop(parsed);
        if let Some(parsed) = replay.get(&loc) {
            return (!halts(parsed)).then(|| Found::Before(parsed.clone()));
        }
        if loaded.contains(&loc) {
            return None;
        }
        let Some(&place) = ahead.places.get(&loc) else {
            // Neither needs reading ahead nor depends on what loads before.
            let Some(bald_coff_archive::Member::Import(bytes)) =
                MemberKey::new(loc).and_then(|_| archives[&loc.0].member(loc.1))
            else {
                return None;
            };
            let import = crate::short_import(paths, loc, bytes).ok().filter(|_| plain)?;
            let ids = crate::import_names(&import).map(|name| names.lookup(&name));
            return Some(Found::Import(import, ids));
        };
        let halted = ahead.ready[place].with(|ready| ready.as_ref().is_none_or(|ready| halts(&ready.entry)));
        (!halted).then_some(Found::Ready(place))
    };
    let mut found: Vec<Option<Found>> = par.iter(members).with_min_len(64).map(find).collect();
    let count = found.iter().position(Option::is_none).unwrap_or(found.len());
    found.truncate(count);
    let new: Vec<(Loaded, Arc<Parsed>, New<'a>)> = (par.into_iter(found).with_min_len(64))
        .map(|found| match found.expect("those not found were cut off") {
            Found::Before(parsed) => (parsed.clone().into(), parsed, New::Nothing),
            // Its entry is made below, with its names' IDs.
            Found::Import(import, ids) => (Loaded::from(Arc::default()), Arc::default(), New::Import(import, ids)),
            Found::Ready(place) => {
                let ready = ahead.ready[place].with(Option::take).expect("a member is queued once");
                let Ready { key, object, entry, fresh, thin } = ready;
                let new = New::Object(key, entry.symbols.clone(), object, thin);
                (Loaded { parsed: entry.clone(), fresh: Some(fresh) }, entry, new)
            }
        })
        .collect();
    let (mut run, mut added, mut thin) = (Vec::with_capacity(count), Vec::with_capacity(count), Vec::new());
    for ((mut loaded, mut entry, new), &(loc, reason)) in new.into_iter().zip(members) {
        match new {
            New::Nothing => {
                run.push(loaded);
                continue;
            }
            New::Object(key, symbols, object, file) => {
                thin.extend(file.map(|file| (loc, file)));
                walk.locs.push(Some(key));
                walk.summaries.push(symbols);
                walk.objects.push(object);
            }
            New::Import(import, ids) => {
                let [public, indirect] = crate::import_names(&import);
                let public = ids[0].unwrap_or_else(|| caches.names.intern_owned(public.into_owned()));
                let indirect = ids[1].unwrap_or_else(|| caches.names.intern_owned(indirect.into_owned()));
                let (public, defined) = crate::imported_ids(&import, reason, [public, indirect]);
                walk.imports.push(import);
                walk.import_ids.push((public, indirect));
                let symbols = ArchiveSymbols { defined, ..Default::default() };
                entry = Arc::new(Parsed { symbols: Arc::new(symbols), ..Default::default() });
                loaded = entry.clone().into();
            }
        }
        run.push(loaded);
        added.push((loc, reason, entry));
    }
    // Each table by itself: thousands of members are added to it.
    let WalkMut { claims, members, replay, .. } = walk;
    let (selected, ledger) = (&mut caches.lto.thin, &inputs.context.dependency_ledger());
    let sets = |par: &bald_par::Par| {
        par.join(
            |_| claims.extend(added.iter().map(|&(_, reason, _)| reason)),
            |_| members.extend(added.iter().map(|&(loc, ..)| loc)),
        )
    };
    par.join(sets, |par| {
        par.join(
            |_| replay.extend(added.iter().map(|(loc, _, entry)| (*loc, entry.clone()))),
            |_| selected.select(thin, ledger),
        )
    });
    run
}
