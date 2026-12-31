//! Archive members a re-placing patch pulls in, as a full link would: the
//! first definer, in link order, of each name the changed objects need
//! that nothing in the image defines, and of each name a changed object
//! gave up that something else still uses. `drop` finds members a full
//! link would no longer pull in.
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_incr_model::{ObjectOrigin, ObjectState, Pinned, Resolved};
use bald_pe_incr_pull_source as source;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};
/// Unplaced state for a new physical owner; admission is proved by the caller.
pub fn fresh_owner(name: String, digest: [u8; 16], origin: ObjectOrigin) -> ObjectState {
    ObjectState {
        name,
        digest,
        origin,
        invariants: 0,
        discarded_comdats: 0,
        contents_comdats: 0,
        has_directives: false,
        private_weak: false,
        no_pdb_module: false,
        section_flags: Default::default(),
        detail: Some(Default::default()),
        ranges: Vec::new(),
    }
}

/// A proved append receives a fresh physical owner slot; no old slot is reused.
///
/// It joins `state.objects` last, though a full link loads it where its
/// first reference is met: so only one whose place has no effect, with no
/// ordered data and no COMDAT the image already has (`defined`), whose
/// first copy would win, and asking only for libraries the link has.
pub fn append<'d>(
    owners: &mut Vec<ObjectState>,
    objects: &mut Vec<(usize, CoffObject<'d>)>,
    (name, body): (String, &'d [u8]),
    archives: &[(String, [u8; 16])],
    defined: impl Fn(&[u8]) -> bool,
) -> Result<(), String> {
    let object = CoffObject::parse(name.clone(), body).map_err(|_| "a member to pull in does not parse")?;
    if bald_pe_incr_refs::policy::directs(&object, false)
        && !bald_pe_incr_namespace::order_independent_with(&object, archives)
    {
        return Err(format!("{name} would be pulled in with directives"));
    }
    if !bald_pe_incr_namespace::order_independent_with(&object, archives) {
        return Err(format!("{name} would be pulled in with data whose order counts"));
    }
    let roles = bald_pe_comdat::comdat_info(&object).map_err(|error| error.to_string())?;
    if let Some(key) = roles.iter().find_map(|role| match role {
        Some(bald_pe_comdat::Comdat::Leader { key, .. }) if defined(key.name(&object)) => Some(key.name(&object)),
        _ => None,
    }) {
        return Err(format!("{name} would be pulled in with a copy of `{}`", String::from_utf8_lossy(key)));
    }
    let digest = bald_pe_write_plan::coff_content_digest(&object);
    owners.push(fresh_owner(name, digest, ObjectOrigin::ArchiveMember));
    // Its directives, if any, compared by a later patch of it.
    if bald_pe_incr_refs::policy::directs(&object, false) {
        let owner = owners.last_mut().expect("just pushed");
        owner.has_directives = true;
        owner.invariants = bald_pe_incr_refs::policy::invariants_digest(&object);
    }
    objects.push((owners.len() - 1, object));
    Ok(())
}

/// Pull in the members the changed objects now need, until none is new.
/// A full link fetches a new member where its first referrer is; one that
/// refers to a member the image loaded after the earliest changed object
/// would fetch that member sooner too.
pub fn pull_all<'a>(
    par: &bald_par::Par,
    state: &mut State,
    archives: &[(&str, bald_coff_archive::Archive<'a>)],
    objects: &mut Vec<(usize, CoffObject<'a>)>,
    given_up: &FxHashMap<u128, Pinned>,
    inputs: &'a source::Inputs,
) -> Result<(), String> {
    let (earliest, linked) = (objects.iter().map(|(index, _)| *index).min().unwrap_or(0), state.objects.len());
    let mut search = Search::default();
    loop {
        let pulls = search.next(par, state, archives, objects, given_up, inputs)?;
        if pulls.is_empty() {
            return Ok(());
        }
        for (name, body) in pulls {
            if moves_member(state, (earliest, linked), body) {
                return Err(format!("{name} would load a member the image has sooner"));
            }
            let (names, added) = (&state.names, &state.added);
            let defined = |name: &[u8]| {
                let key = bald_pe_incr_state::state::name_key(name);
                names.search(key).is_ok() || added.contains(key)
            };
            append(&mut state.objects, objects, (name, body), &state.archives, defined)?;
        }
    }
}

/// Whether a member to pull in refers to a name a member the image has
/// defines, one it loaded at or after `earliest` (of the first `linked`
/// objects, before this patch's pulls): a full link fetching the new
/// member there would fetch that one sooner too.
pub fn moves_member(state: &State, (earliest, linked): (usize, usize), body: &[u8]) -> bool {
    let Ok(object) = CoffObject::parse(String::new(), body) else { return true };
    object.symbols.iter().any(|symbol| {
        symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
            && symbol.section_number == 0
            && symbol.value == 0
            && {
                let key = name_key(object.symbol_name(&symbol));
                let owner = match state.resolve_key(key) {
                    Some(Resolved::Defined { rva, .. }) => state.owner_of(rva),
                    Some(_) => None,
                    None => state.collected.as_ref().and_then(|table| table.get(key)).map(|row| row.owner as usize),
                };
                owner.is_some_and(|o| (earliest..linked).contains(&o) && state.objects[o].is_member())
            }
    })
}

pub mod provide;

/// Plain names changed objects gave up that only the patch uses, with each
/// object (`given_up`).
pub type Free = Vec<(usize, Pinned)>;

/// Names changed objects gave up that something else still uses, outside
/// COMDATs (which keep their old copy): another object must define them
/// now. Then the shared COMDATs they gave up that something else uses:
/// each old copy stands for another object's (`provide`). Then, with each
/// object, other plain names only the patch uses (`State::movable`). Last,
/// every object that gave a name up.
pub fn given_up(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
) -> (FxHashMap<u128, Pinned>, Vec<Pinned>, Free, Vec<usize>) {
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    // Each object's, in parallel, then gathered in object order.
    let each: Vec<Vec<(bool, bool, usize, &Pinned)>> = par
        .iter(objects)
        .map_par(|par, (index, object)| {
            let Some(detail) = &state.objects[*index].detail else {
                return Vec::new();
            };
            let defined = defined_keys(par, object);
            let slots = state.slots(detail);
            (detail.pinned.iter())
                .filter(|pin| !defined.contains(&pin.key))
                .map(|pin| {
                    let slot = slots.at(pin.rva);
                    (
                        slot.is_some_and(|s| bald_pe_incr_model::keys::shared(&s.key)),
                        state.movable(pin.key),
                        *index,
                        pin,
                    )
                })
                .collect()
        })
        .collect();
    let (mut out, mut comdats, mut free) = (FxHashMap::default(), Vec::new(), Vec::new());
    let owners = each.iter().filter_map(|names| Some(names.first()?.2)).collect();
    for (comdat, movable, index, pin) in each.into_iter().flatten() {
        match (comdat, movable) {
            (false, true) => free.push((index, pin.clone())),
            (true, true) => {}
            (true, false) => comdats.push(pin.clone()),
            (false, false) => _ = out.insert(pin.key, pin.clone()),
        }
    }
    (out, comdats, free, owners)
}

/// Names cold objects gave up (with each object): those the full link kept
/// as COMDATs whose copies all select ANY (`State::any_comdats`), and the
/// rest. A cold object's detail has no slot for the copy it no longer has.
/// A changed object's copy takes the name over, as a plain one's would. Each
/// COMDAT stays pinned in its cold detail, as a warm object's does, so the
/// gap keeps the copy standing in for it (`keys::keeps_copy`).
pub fn split_comdats(
    par: &bald_par::Par,
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
    given_up: Vec<(usize, Pinned)>,
) -> (Vec<Pinned>, Vec<Pinned>) {
    let changed: FxHashSet<u128> = objects.iter().flat_map(|(_, object)| defined_keys(par, object)).collect();
    let (comdats, plain): (Vec<_>, Vec<_>) = given_up.into_iter().partition(|(_, pin)| {
        !changed.contains(&pin.key)
            && state
                .names
                .search(pin.key)
                .is_ok_and(|at| state.any_comdats.get(at / 64).is_some_and(|word| word >> (at % 64) & 1 == 1))
    });
    for (index, pin) in &comdats {
        state.objects[*index].detail.iter_mut().for_each(|detail| detail.pinned.push(pin.clone()));
    }
    bald_pe_incr_cold::reserve_jumps(state, &plain);
    (comdats.into_iter().map(|(_, pin)| pin).collect(), plain.into_iter().map(|(_, pin)| pin).collect())
}

/// The slot each given-up name had in the object that gave it up: (old
/// address, output, offset, capacity). Data its new owner places there
/// keeps its address.
pub fn vacated(
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    given_up: &FxHashMap<u128, Pinned>,
) -> Vec<(u64, u32, u64, u64)> {
    // The first of the objects that had each name, and a slot at its address.
    let mut found = FxHashMap::default();
    for detail in objects.iter().filter_map(|(index, _)| state.objects[*index].detail.as_ref()) {
        if found.len() == given_up.len() {
            break;
        }
        let slots = state.slots(detail);
        for key in detail.pinned.iter().map(|pin| pin.key) {
            if let Some(pin) = given_up.get(&key)
                && !found.contains_key(&key)
                && let Some(s) = slots.at(pin.rva)
            {
                found.insert(key, (pin.rva, s.out, s.off, s.capacity));
            }
        }
    }
    given_up.keys().filter_map(|key| found.get(key).copied()).collect()
}

pub(crate) fn defined_keys(par: &bald_par::Par, object: &CoffObject<'_>) -> FxHashSet<u128> {
    use rayon::prelude::*;
    let defined = |s: &bald_coff_types::Symbol| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0;
    let key = |s: bald_coff_types::Symbol| name_key(object.symbol_name(&s));
    // A Debug object defines tens of thousands of names to hash.
    if object.symbols.len() < 4096 {
        object.symbols.iter().filter(defined).map(key).collect()
    } else {
        object.symbols.par_iter(par).filter(defined).map(key).collect()
    }
}

/// Whether anything needs pulling in: a name the objects need that nothing
/// defines, or a given-up name no object defines now.
pub fn needed(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    given_up: &FxHashMap<u128, Pinned>,
) -> bool {
    !needed_keys(par, state, objects, given_up).is_empty()
}

fn needed_keys(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    given_up: &FxHashMap<u128, Pinned>,
) -> FxHashSet<u128> {
    let defined = all_defined(par, objects);
    let mut needed: FxHashSet<u128> = given_up.keys().copied().filter(|key| !defined.contains(key)).collect();
    add_unresolved(par, state, objects, &defined, &mut needed);
    needed
}

fn all_defined(par: &bald_par::Par, objects: &[(usize, CoffObject<'_>)]) -> FxHashSet<u128> {
    use bald_par::ParIteratorExt;
    use rayon::prelude::*;
    // A chain of members takes a round for each: one is not worth waking the pool.
    let [(_, object)] = objects else {
        return par.iter(objects).map_par(|par, (_, o)| defined_keys(par, o)).flatten().collect();
    };
    defined_keys(par, object).into_iter().collect()
}

/// Add the names `objects` need that nothing in the image defines, nor `defined` holds.
fn add_unresolved(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
    defined: &FxHashSet<u128>,
    needed: &mut FxHashSet<u128>,
) {
    use rayon::prelude::*;
    let importable = |key: u128| state.importable.names.binary_search_by_key(&key, |e| e.0).is_ok();
    let unresolved = |(_, object): &(usize, CoffObject<'_>)| -> Vec<u128> {
        let need = |symbol: bald_coff_types::Symbol| {
            // Undefined externals (not commons, not weak) the link must resolve.
            if symbol.section_number != 0 || symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.value != 0 {
                return None;
            }
            let key = name_key(object.symbol_name(&symbol));
            let unresolved = state.resolve_key(key).is_none() && !collected(state, key) || state.weak_default(key);
            (unresolved && !defined.contains(&key) && !importable(key)).then_some(key)
        };
        object.symbols.iter().filter_map(need).collect()
    };
    let [object] = objects else { return par.extend(needed, par.iter(objects).flat_map_iter(unresolved)) };
    needed.extend(unresolved(object));
}

/// Whether the image has the object that defines a name, but not the
/// definition, which section GC left out.
fn collected(state: &State, key: u128) -> bool {
    state.collected.as_ref().is_some_and(|table| table.get(key).is_some())
}

/// The rounds of `pull_all`. Each looks up only what the last one's members
/// need: a name looked up before pulled its member then, or never does.
#[derive(Default)]
struct Search {
    /// The objects taken into account so far, and the names they define.
    objects: usize,
    defined: FxHashSet<u128>,
    /// The names looked up so far.
    asked: FxHashSet<u128>,
    /// The names of the image's objects (`name_key`) and those pulled in.
    linked: FxHashSet<u128>,
    rounds: usize,
    /// Each archive index name's first definer: (archive, index entry).
    first: FxHashMap<u128, (usize, usize)>,
}

/// The rounds that read the archives' indexes through, rather than build
/// `Search::first` for the rounds after them.
const SCANS: usize = 3;

impl Search {
    /// The members to pull in next: (object name, bytes). `archives` are the
    /// link's archives in link order, parsed.
    fn next<'a>(
        &mut self,
        par: &bald_par::Par,
        state: &State,
        archives: &[(&str, bald_coff_archive::Archive<'a>)],
        objects: &[(usize, CoffObject<'_>)],
        given_up: &FxHashMap<u128, Pinned>,
        inputs: &'a source::Inputs,
    ) -> Result<Vec<(String, &'a [u8])>, String> {
        let new = &objects[self.objects..];
        self.defined.extend(all_defined(par, new));
        let mut needed = FxHashSet::default();
        if self.objects == 0 {
            needed.extend(given_up.keys().copied().filter(|key| !self.defined.contains(key)));
        }
        add_unresolved(par, state, new, &self.defined, &mut needed);
        self.objects = objects.len();
        needed.retain(|&key| self.asked.insert(key));
        if needed.is_empty() {
            return Ok(Vec::new());
        }
        if self.linked.is_empty() {
            self.linked = state.objects.iter().map(|o| name_key(o.name.as_bytes())).collect();
        }
        let entries = || {
            (archives.iter().enumerate()).flat_map(|(a, (_, archive))| {
                archive.index.iter().enumerate().map(move |(i, e)| (name_key(e.0), (a, i)))
            })
        };
        self.rounds += 1;
        let mut found: Vec<(u128, (usize, usize))> = if self.rounds <= SCANS {
            entries().filter(|(key, _)| needed.remove(key)).collect()
        } else {
            if self.first.is_empty() {
                for (key, at) in entries() {
                    self.first.entry(key).or_insert(at);
                }
            }
            needed.iter().filter_map(|key| Some((*key, *self.first.get(key)?))).collect()
        };
        found.sort_unstable_by_key(|(_, at)| *at);
        let mut pulls = Vec::new();
        for (key, (archive, entry)) in found {
            let (path, archive) = &archives[archive];
            let offset = archive.index[entry].1;
            let at = archive
                .members
                .binary_search_by_key(&offset, |(offset, _)| *offset)
                .map_err(|_| format!("{path}'s index names a missing member"))?;
            let member = &archive.names[at];
            if member.is_empty() {
                return Err(format!("{path} would add a member that shares its name"));
            }
            let (object, external) = source::location(path, &archive.members[at].1, member);
            let name = name_key(object.as_bytes());
            if self.linked.contains(&name) {
                continue;
            }
            // Already selected members are handled by their changed-object
            // proofs. Only a new extraction can replace an unproved default.
            if state.weak_default(key) {
                return Err(format!("{path} would add a member that overrides a weak external's default"));
            }
            let body = match archive.members[at].1 {
                bald_coff_archive::Member::Coff(body) => body,
                bald_coff_archive::Member::Thin(_) => {
                    inputs.read(external.as_ref().and_then(|p| p.to_str()).ok_or("thin member path is not UTF-8")?)?
                }
                bald_coff_archive::Member::Import(_) => continue,
                bald_coff_archive::Member::Meta => {
                    return Err(format!("{path} would add a member a patch cannot place"));
                }
            };
            if body.starts_with(b"BC\xC0\xDE") || body.starts_with(&[0xDE, 0xC0, 0x17, 0x0B]) {
                return Err(format!("{path} would add bitcode requiring the LTO frontend"));
            }
            self.linked.insert(name);
            pulls.push((object, body));
        }
        Ok(pulls)
    }
}

/// The names the changed objects newly refer to that the image resolves.
/// lld-link and GNU ld queue a library's member for a name still undefined
/// when they read the library, even if an object later on the command line
/// defines it, so such a reference can pull a member (`shadowed`).
///
/// Fails where such a reference may load an import a weak one lacks.
pub fn new_references(
    par: &bald_par::Par,
    state: &State,
    objects: &[(usize, CoffObject<'_>)],
) -> Result<FxHashSet<u128>, String> {
    if let Some(reason) = weak_import(par, state, objects) {
        return Err(reason);
    }
    let importable = |key: u128| {
        state.importable.names.binary_search_by_key(&key, |e| e.0).is_ok()
            && !matches!(state.resolve_key(key), Some(bald_pe_incr_model::Resolved::Defined { .. }))
    };
    use rayon::prelude::*;
    Ok(par
        .iter(objects)
        .flat_map_iter(|(index, object)| {
            object.symbols.iter().filter_map(move |symbol| {
                if symbol.section_number != 0 || symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.value != 0 {
                    return None;
                }
                let key = name_key(object.symbol_name(&symbol));
                // A weak external's default is `needed`'s to handle. A name whose
                // first definer in the archives is an import member pulls only
                // that member (`shadowed` passes it by), never an object.
                // Section GC comes after the selection: a definition it left
                // out was found in the same way.
                if collected(state, key) {
                    return Some(key);
                }
                if state.resolve_key(key).is_none() || state.weak_default(key) || importable(key) {
                    return None;
                }
                (bald_pe_incr_live_users::uses(state, key, *index as u32) != Some(true)).then_some(key)
            })
        })
        .collect())
}

/// Why a patch must link in full: a changed object newly refers to an
/// import one of whose names (`X` or `__imp_X`) a weak reference left at its
/// default. A full link would load the import, and might bind both to it.
fn weak_import(par: &bald_par::Par, state: &State, objects: &[(usize, CoffObject<'_>)]) -> Option<String> {
    use bald_pe_incr_roots::Action;
    use rayon::prelude::*;
    let names = &state.importable.names;
    let spec =
        |key: u128| names.binary_search_by_key(&key, |entry| entry.0).ok().map(|at| state.importable.entry(at).spec());
    let defaulted = |key: u128| match state.resolve_key(key) {
        Some(Resolved::Absolute(_)) => true,
        Some(Resolved::Defined { .. }) => state.roots.as_ref().is_some_and(|roots| {
            roots
                .for_key(key)
                .any(|root| matches!(root.action, Action::Alias(_) | Action::Conditional | Action::Unknown))
        }),
        Some(Resolved::Address(_) | Resolved::Gone) | None => false,
    };
    if names.is_empty() {
        return None;
    }
    par.iter(objects).find_map_first(|(index, object)| {
        object.symbols.iter().find_map(|symbol| {
            if symbol.section_number != 0 || symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.value != 0 {
                return None;
            }
            let name = object.symbol_name(&symbol);
            let key = name_key(name);
            let import = spec(key)?;
            let sibling = match name.strip_prefix(b"__imp_") {
                Some(plain) => name_key(plain),
                None => name_key(&[b"__imp_", name].concat()),
            };
            let defaulted = defaulted(key) || spec(sibling) == Some(import) && defaulted(sibling);
            (defaulted && bald_pe_incr_live_users::uses(state, key, *index as u32) != Some(true)).then(|| {
                format!(
                    "{} may load the import `{}`, which has a weak default",
                    object.name,
                    String::from_utf8_lossy(name)
                )
            })
        })
    })
}

/// Why a patch must link in full: a library's first definer of a name in
/// `keys` is a member the image lacks, which a full link may pull in.
pub fn shadowed(
    state: &State,
    archives: &[(&str, bald_coff_archive::Archive<'_>)],
    keys: &FxHashSet<u128>,
) -> Option<String> {
    if keys.is_empty() {
        return None;
    }
    let linked: FxHashSet<&str> = state.objects.iter().map(|o| o.name.as_str()).collect();
    let mut found = FxHashSet::default();
    for (path, archive) in archives {
        for &(name, offset) in &archive.index {
            let key = name_key(name);
            if !keys.contains(&key) || !found.insert(key) {
                continue;
            }
            let Ok(at) = archive.members.binary_search_by_key(&offset, |(offset, _)| *offset) else {
                return Some(format!("{path}'s index names a missing member"));
            };
            if matches!(archive.members[at].1, bald_coff_archive::Member::Import(_)) {
                continue;
            }
            let (object, _) = source::location(path, &archive.members[at].1, &archive.names[at]);
            if !linked.contains(object.as_str()) {
                return Some(format!("a new reference may pull {object} in for a name an object defines"));
            }
        }
    }
    None
}

/// Add rustc's new codegen-unit objects to the patch: loose ones among the
/// `changed` inputs (those `added` names, when the build says which it
/// added), and the units a rebuilt archive among them gained that the
/// current `selected` objects name (rustc repartitioning an rlib's units
/// after an edit). Their admission is proved later (`fresh_owner`).
pub fn new_units<'n>(
    state: &mut State,
    changed: &[&str],
    added: Option<&[String]>,
    selected: impl Iterator<Item = &'n str>,
) {
    for &name in changed {
        if name.ends_with(".rcgu.o")
            && added.is_none_or(|units| units.iter().any(|unit| unit == name))
            && !state.objects.iter().any(|o| o.name == name)
            && !state.archives.iter().any(|(path, _)| path == name)
        {
            state.objects.push(fresh_owner(name.to_owned(), ObjectState::UNRECORDED, ObjectOrigin::Loose));
        }
    }
    let known: FxHashSet<&str> = state.objects.iter().map(|o| o.name.as_str()).collect();
    let fresh: Vec<String> = selected
        .filter(|name| {
            !known.contains(name)
                && name.ends_with(".rcgu.o)")
                && name.rsplit_once('(').is_some_and(|(archive, _)| {
                    changed.contains(&archive) && state.archives.iter().any(|(path, _)| path == archive)
                })
        })
        .map(str::to_owned)
        .collect();
    for name in fresh {
        state.objects.push(fresh_owner(name, ObjectState::UNRECORDED, ObjectOrigin::ArchiveMember));
    }
}
