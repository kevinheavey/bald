//! Members read ahead, made ready to load.
//!
//! The walk takes members one at a time, tens of thousands in a large link.
//! Everything about one that does not depend on the walk's order is worked
//! out here, by every worker: its names' IDs, its queue entry, and which of
//! its names the walk has not come across.
use crate::walk::WalkMut;
use crate::{Caches, QueueLoad, set_origin};
use anyhow::Result;
use bald_archive_extract::Frontier;
use bald_coff_directive_option::DirectiveOption;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_fresh::Fresh;
use bald_pe_extract_queue::Parsed;
use bald_pe_extract_types::{ArchiveSymbols, MemberKey, ParsedCoff, PlannedSymbols};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::sync::Arc;

/// Fewer members than this are loaded one by one.
pub const MIN_MEMBERS: usize = 64;

/// Makes an object's queue entry, given what finds a name's ID.
pub type MakeEntry<'e, 'a> =
    dyn Fn(&ParsedCoff<'a>, &Arc<ArchiveSymbols>, &mut dyn FnMut(&[u8]) -> usize) -> Parsed + Sync + 'e;

/// A member parsed ahead, whether from a file of its own, and the length of
/// its archive's name in its own.
pub(crate) struct Member<'a> {
    pub key: MemberKey,
    pub object: ParsedCoff<'a>,
    pub planned: PlannedSymbols<'a>,
    pub thin: bool,
    pub length: u32,
}

struct Ready<'a> {
    key: MemberKey,
    object: ParsedCoff<'a>,
    entry: Arc<Parsed>,
    fresh: Fresh,
    thin: bool,
}

/// What one walk read ahead: a later one has come across other names.
#[derive(Default)]
pub struct Ahead<'a> {
    pub(crate) parsed: Vec<Member<'a>>,
    ready: FxHashMap<(usize, u64), Ready<'a>>,
    /// Objects to classify while the walk goes on (`classify_ahead`).
    pub behind: Vec<ParsedCoff<'a>>,
    /// Those to add to them once members were read ahead: until then every
    /// worker is busy.
    pub waiting: Vec<ParsedCoff<'a>>,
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

/// Work out the COMDAT roles of `objects`, whose names have IDs in `table`,
/// on other workers: the walk leaves them idle.
pub fn classify_behind<'s, 'a: 's>(scope: bald_par::Scope<'_, 's>, mut objects: Vec<ParsedCoff<'a>>, table: u64) {
    const JOB: usize = 32;
    while !objects.is_empty() {
        let job = objects.split_off(objects.len().saturating_sub(JOB));
        scope.spawn(move |_, _| job.iter().for_each(|object| bald_pe_comdat::classify_ahead(object, table)));
    }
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
        .flat_map_iter(|member| {
            let asked = asked(&member.object, member.planned.symbols());
            let asked = asked.filter(|name| known.lookup(name).is_none()).map(|name| Cow::Owned(name.to_vec()));
            member.planned.unknown_names().cloned().chain(asked)
        })
        .collect();
    caches.names.intern_all(par, missing);
    let known = &*caches.names;
    let id = |name: &[u8]| known.lookup(name).expect("its names were interned above");
    let ready: Vec<Result<(Arc<ArchiveSymbols>, Ready<'a>)>> = par
        .into_iter(parsed)
        .map(|Member { key, mut object, planned, thin, length }| {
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
            Ok((symbols, Ready { key, object, entry, fresh, thin }))
        })
        .collect();
    caches.ahead.behind.append(&mut caches.ahead.waiting);
    caches.ahead.behind.extend(ready.iter().flatten().map(|(_, ready)| ready.object.clone()));
    caches.objects.reserve(ready.len());
    caches.ahead.ready.reserve(ready.len());
    caches.lto.expect_thin(ready.len());
    for member in ready {
        let (symbols, ready) = member?;
        caches.objects.insert(ready.key.object_key(), ready.object.clone());
        caches.symbols.insert(ready.key.object_key(), symbols);
        caches.ahead.ready.insert(ready.key.location(), ready);
    }
    Ok(())
}

/// Load `loc` for the name `reason` if it is ready, as [`crate::load`] would.
pub(crate) fn take<'a>(
    walk: &mut WalkMut<'_, 'a>,
    caches: &mut Caches<'_, '_, 'a>,
    loc: (usize, u64),
    reason: usize,
) -> Option<QueueLoad> {
    if walk.members.contains(&loc) {
        return None;
    }
    let Ready { key, object, entry, fresh, thin } = caches.ahead.ready.remove(&loc)?;
    walk.claims.insert(reason);
    walk.members.insert(loc);
    if thin && !caches.lto.thin_selected_before(loc) {
        caches.lto.take_thin(loc);
    }
    walk.locs.push(Some(key));
    walk.summaries.push(entry.symbols.clone());
    walk.objects.push(object);
    walk.replay.insert(loc, entry.clone());
    Some(QueueLoad::LoadedObject(entry, Some(fresh)))
}
