#![forbid(unsafe_code)]
mod facts;
pub mod import_order;
pub mod plan;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL};
use bald_failure::Failure;
use bald_input_cache_state::CacheRead;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_provider_facts::codec::{self, Aligner, Owner};
use bald_pe_incr_pseudo_state::View;
use bald_pe_incr_source_state::Pending;
use bald_pe_incr_state::state::{State, name_key};
use bald_relink_reason::Decline;
use bald_relink_reuse::Session;
use facts::{bindings, definitions, eligible, fixed, key};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
/// How the full link chooses between competing nonsection definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    pub allow_multiple: bool,
    /// GNU ld's rule: an absolute definition replaces a COMMON. LLD keeps the COMMON.
    pub absolute_replaces_common: bool,
}
impl Policy {
    fn encode(self) -> u8 {
        u8::from(self.allow_multiple) | u8::from(self.absolute_replaces_common) << 1
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        match bytes {
            &[flags @ 0..=3] => Some(Self { allow_multiple: flags & 1 != 0, absolute_replaces_common: flags & 2 != 0 }),
            _ => None,
        }
    }
    /// Whether `rows` (without a section definition) select a COMMON.
    fn selects_common(self, rows: &[codec::Definer]) -> bool {
        rows.iter().any(|row| row.kind == 3) && !(self.absolute_replaces_common && rows.iter().any(|row| row.kind == 1))
    }
}
/// Called during a full link in the already-open PE derived session.
pub fn record(
    par: &bald_par::Par,
    session: &Session,
    generation: [u8; 16],
    objects: &[CoffObject<'_>],
    states: &[bald_pe_incr_model::ObjectState],
    view: View<'_>,
    policy: Policy,
) -> Result<(), Failure> {
    let managed = view.aliases().rows().map(|alias| alias.source).collect();
    record_managed(par, session, generation, objects, states, &managed, policy)
}
/// Retain native COMMON providers even when auto-imports are disabled.
pub fn record_common(
    par: &bald_par::Par,
    session: &Session,
    generation: [u8; 16],
    objects: &[CoffObject<'_>],
    states: &[bald_pe_incr_model::ObjectState],
    prepared: &bald_pe_write_prepare::Prepared<'_>,
    policy: Policy,
) -> Result<(), Failure> {
    let managed: BTreeSet<_> = objects
        .iter()
        .flat_map(|object| {
            object
                .symbols
                .iter()
                .filter(|symbol| symbol.common_size().is_some())
                .map(|symbol| name_key(object.symbol_name(&symbol)))
        })
        .collect();
    if managed.is_empty() {
        return Ok(());
    }
    let bytes: Vec<_> = managed.iter().flat_map(|key| key.to_le_bytes()).collect();
    session.record_owned(key(generation, b"common-managed", 0), bytes);
    record_managed(par, session, generation, objects, states, &managed, policy)?;
    bald_pe_incr_common::record(session, generation, prepared)
}
fn record_managed(
    par: &bald_par::Par,
    session: &Session,
    generation: [u8; 16],
    objects: &[CoffObject<'_>],
    states: &[bald_pe_incr_model::ObjectState],
    managed: &BTreeSet<u128>,
    policy: Policy,
) -> Result<(), Failure> {
    if managed.is_empty() {
        return Ok(());
    }
    let mut definers = managed.iter().map(|&key| (key, Vec::new())).collect::<BTreeMap<_, _>>();
    let alignments = bald_pe_write_symbols::symbols::common_alignments(objects)
        .into_iter()
        .map(|(name, value)| (name_key(name), value))
        .collect::<BTreeMap<_, _>>();
    // Each object's facts are its own: scan them in parallel, then record
    // them in object order.
    let scans = par
        .iter(objects)
        .enumerate()
        .map(|(owner, object)| scan(object, u32::try_from(owner).ok()?, states, managed))
        .collect::<Option<Vec<_>>>()
        .ok_or(Failure::Malformed)?;
    let mut alignment_owners = BTreeMap::<u128, Vec<Aligner>>::new();
    let mut owners = Vec::new();
    for (owner, scan) in (0u32..).zip(scans) {
        for row in &scan.aligned {
            alignment_owners.entry(row.key).or_default().push(Aligner { owner, guard: scan.guard, value: row.value });
        }
        for name in scan.spellings {
            session.record(key(generation, b"spelling", name_key(name)), name);
        }
        if let Some(fixed) = scan.fixed {
            let row = Owner { guard: scan.guard, fixed, bindings: scan.bindings, alignments: scan.aligned };
            owners.push((owner, row));
        }
        for (key, row) in scan.definitions {
            definers.get_mut(&key).ok_or(Failure::Malformed)?.push(row);
        }
    }
    for (owner, row) in owners {
        for (key, bytes) in row.indexed(generation, owner).ok_or(Failure::Malformed)? {
            session.record_owned(key, bytes);
        }
        session.record_owned(key(generation, b"owner", u128::from(owner)), row.encode());
    }
    for (name, rows) in definers {
        session.record_owned(
            key(generation, b"definers", name),
            codec::encode_selection(
                alignments.get(&name).copied().unwrap_or(1),
                &rows,
                alignment_owners.get(&name).map_or(&[], Vec::as_slice),
            ),
        );
    }
    session.record(key(generation, b"policy", 0), &[policy.encode()]);
    Ok(())
}
/// One object's provider facts. Only an owner (one with bindings or
/// directives) has a `fixed` digest and spellings.
struct Scan<'a> {
    guard: u64,
    fixed: Option<u64>,
    bindings: Vec<codec::Binding>,
    aligned: Vec<codec::Alignment>,
    spellings: Vec<&'a [u8]>,
    definitions: BTreeMap<u128, codec::Definer>,
}
fn scan<'a>(
    object: &'a CoffObject<'_>,
    owner: u32,
    states: &[bald_pe_incr_model::ObjectState],
    managed: &BTreeSet<u128>,
) -> Option<Scan<'a>> {
    let bindings = bindings(object, managed)?;
    let owns = !bindings.is_empty() || object.directives().len() != 0;
    let guard = if owns { states.get(owner as usize)?.invariants } else { 0 };
    let spellings = if owns {
        (object.symbols.iter())
            .filter(|symbol| {
                symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                    && (symbol.section_number == IMAGE_SYM_ABSOLUTE || symbol.common_size().is_some())
                    && eligible(managed, object.symbol_name(symbol))
            })
            .map(|symbol| object.symbol_name(&symbol))
            .collect()
    } else {
        Vec::new()
    };
    Some(Scan {
        guard,
        fixed: owns.then(|| fixed(object, managed)),
        aligned: facts::alignments(object, managed),
        definitions: definitions(object, owner, managed, guard),
        bindings,
        spellings,
    })
}
fn recorded_commons(session: &Session, state: &State<'_>) -> Option<BTreeSet<u128>> {
    let bytes = session.retained(key(state.generation.0, b"common-managed", 0))?;
    Some(bytes.as_chunks::<16>().0.iter().map(|key| u128::from_le_bytes(*key)).collect())
}
/// The names that some object of the full link declared as commons.
pub fn common_names(state: &State<'_>, cache: CacheRead<'_>) -> BTreeSet<u128> {
    (Session::open_proven(cache, bald_relink_reuse::ReuseStore::Pe))
        .and_then(|session| recorded_commons(&session, state))
        .unwrap_or_default()
}
#[derive(Default)]
pub struct Prepared {
    pub prior: Vec<(usize, u128)>,
    pub values: Vec<(u128, Resolved)>,
    pub replay: Vec<u128>,
    pub pending: Option<Pending>,
    common: Vec<plan::Request>,
    pub common_changes: Vec<bald_pe_incr_common::Change>,
    publics: Vec<(Vec<u8>, u64, u32)>,
}
pub(crate) fn prepare(
    state: &mut State<'_>,
    objects: &plan::CheckedObjects<'_, '_>,
    cache: CacheRead<'_>,
) -> Result<Prepared, Decline> {
    if !objects.iter().any(|((owner, _), digest)| state.objects[*owner].invariants != *digest) {
        return Ok(Prepared::default());
    }
    // Only a fixed-binding transition opens this session; ordinary body edits
    // retain their established path and make no derived-store lookups.
    let session = Session::open_proven(cache, bald_relink_reuse::ReuseStore::Pe)
        .ok_or("absolute provider facts have no derived store")?;
    let managed: BTreeSet<u128> = if let Some(view) = state.pseudo.as_deref().and_then(View::parse) {
        view.aliases().rows().map(|alias| alias.source).collect()
    } else {
        let Some(names) = recorded_commons(&session, state) else { return Ok(Prepared::default()) };
        names
    };
    let managed = &managed;
    let mut changed = BTreeMap::new();
    let mut guards = BTreeMap::new();
    let mut changed_alignments = BTreeMap::new();
    let mut prior = Vec::new();
    let mut affected = BTreeSet::new();
    let mut rows = Vec::new();
    for ((owner, object), &guard) in objects.iter() {
        if state.objects[*owner].invariants == guard {
            continue;
        }
        let current = bindings(object, managed).ok_or("conflicting absolute definitions within an owner")?;
        let fixed = fixed(object, managed);
        let aligned = facts::alignments(object, managed);
        let old_guard = state.objects[*owner].invariants;
        let old = if let Some(bytes) = session.retained(key(state.generation.0, b"owner", *owner as u128)) {
            let old = Owner::decode(&bytes).ok_or("unreadable absolute provider owner")?;
            if old.guard != old_guard || old.fixed != fixed {
                return Err("absolute provider source proof is stale or its fixed bindings changed".into());
            }
            old
        } else {
            if old_guard != fixed {
                return Err("a fixed binding or directive changed without an absolute ownership proof".into());
            }
            Owner { guard: old_guard, fixed, bindings: Vec::new(), alignments: Vec::new() }
        };
        for (name, was_defined) in facts::delta(&old.bindings, &current) {
            if was_defined {
                prior.push((*owner, name));
            }
            affected.insert(name);
        }
        affected.extend(facts::alignment_delta(&old.alignments, &aligned));
        guards.insert(*owner, guard);
        changed_alignments.insert(*owner, aligned.clone());
        let next = Owner { guard, fixed, bindings: current, alignments: aligned };
        rows.extend(
            next.indexed(state.generation.0, u32::try_from(*owner).map_err(|_| "provider owner exceeds u32")?)
                .ok_or("invalid provider index facts")?,
        );
        rows.push((key(state.generation.0, b"owner", *owner as u128), next.encode()));
        changed.insert(
            *owner,
            definitions(object, u32::try_from(*owner).map_err(|_| "absolute owner exceeds u32")?, managed, guard),
        );
    }
    if changed.is_empty() {
        return Ok(Prepared::default());
    }
    let policy = session.retained(key(state.generation.0, b"policy", 0)).ok_or("missing absolute selection policy")?;
    let policy = Policy::decode(&policy).ok_or("unreadable absolute selection policy")?;
    let mut values = Vec::new();
    let mut common = Vec::new();
    let mut common_changes = Vec::new();
    let spellings = std::cell::OnceCell::new();
    for name in affected {
        let selection = codec::decode_selection(
            &session.retained(key(state.generation.0, b"definers", name)).ok_or("missing exact nonsection definers")?,
        )
        .ok_or("unreadable exact nonsection definers")?;
        let mut definers = selection.rows;
        let had_real = definers.iter().any(|row| matches!(row.kind, 1 | 3));
        let mut aligners = selection.aligners;
        for row in &mut aligners {
            if changed_alignments.contains_key(&(row.owner as usize)) {
                continue;
            }
            let owner = state.objects.get(row.owner as usize).ok_or("COMMON alignment owner is absent")?;
            if row.guard == owner.invariants {
                continue;
            }
            if bald_pe_incr_provider_facts::lookup(state.generation.0, row.owner, owner.invariants, name, 4, |key| {
                session.retained(key)
            }) == Some(row.value)
            {
                row.guard = owner.invariants;
                continue;
            }
            let proof = Owner::decode(
                &session
                    .retained(key(state.generation.0, b"owner", u128::from(row.owner)))
                    .ok_or("missing COMMON alignment owner proof")?,
            )
            .ok_or("unreadable COMMON alignment owner proof")?;
            if proof.guard != owner.invariants
                || !proof.alignments.iter().any(|a| a.key == name && a.value == row.value)
            {
                return Err("COMMON alignment source proof is stale".into());
            }
            row.guard = owner.invariants;
        }
        aligners.retain(|row| !changed_alignments.contains_key(&(row.owner as usize)));
        for (&owner, aligned) in &changed_alignments {
            if let Ok(at) = aligned.binary_search_by_key(&name, |a| a.key) {
                aligners.push(Aligner {
                    owner: u32::try_from(owner).map_err(|_| "COMMON alignment owner exceeds u32")?,
                    value: aligned[at].value,
                    guard: guards[&owner],
                });
            }
        }
        aligners.sort_unstable_by_key(|row| row.owner);
        let alignment = if selection.alignment == 0 { 0 } else { aligners.iter().map(|a| a.value).max().unwrap_or(1) };
        let before = if policy.selects_common(&definers) && !definers.iter().any(|r| r.kind == 2) {
            match state.resolve_key(name) {
                Some(Resolved::Defined { rva, out }) => Some(bald_pe_incr_common::Span {
                    rva,
                    output: out,
                    size: definers.iter().filter(|r| r.kind == 3).map(|r| u64::from(r.value)).max().unwrap(),
                }),
                _ => {
                    return Err("COMMON selection does not match its recorded binding class".into());
                }
            }
        } else {
            None
        };
        for row in &mut definers {
            if changed.contains_key(&(row.owner as usize)) {
                continue;
            }
            if !matches!(row.kind, 1 | 3) {
                return Err("absolute provider competes with an unchanged section or common".into());
            }
            let owner = state.objects.get(row.owner as usize).ok_or("absolute definer owner is absent")?;
            if row.guard == owner.invariants {
                continue;
            }
            if bald_pe_incr_provider_facts::lookup(
                state.generation.0,
                row.owner,
                owner.invariants,
                name,
                row.kind,
                |key| session.retained(key),
            ) == Some(u64::from(row.value))
            {
                row.guard = owner.invariants;
                continue;
            }
            let proof = Owner::decode(
                &session
                    .retained(key(state.generation.0, b"owner", u128::from(row.owner)))
                    .ok_or("missing unchanged absolute owner proof")?,
            )
            .ok_or("unreadable unchanged absolute owner proof")?;
            if proof.guard != owner.invariants
                || !proof.bindings.iter().any(|b| b.key == name && b.value == row.value && b.kind == row.kind)
            {
                return Err("unchanged absolute definer proof is stale".into());
            }
            row.guard = owner.invariants;
        }
        definers.retain(|row| !changed.contains_key(&(row.owner as usize)));
        for defs in changed.values() {
            if let Some(row) = defs.get(&name) {
                definers.push(*row);
            }
        }
        definers.sort_unstable_by_key(|row| row.owner);
        if definers.is_empty() && !had_real {
            // An alignment-only declaration cannot retire a generated import.
            rows.push((
                key(state.generation.0, b"definers", name),
                codec::encode_selection(alignment, &definers, &aligners),
            ));
            continue;
        }
        // Like the full PE resolver, a section definition wins over the
        // others, and `policy` orders COMMON and ABS. Conflicting ABS records still diagnose even
        // when a COMMON supplies the selected address.
        let mut absolute = definers.iter().filter(|r| r.kind == 1);
        if let Some(first) = absolute.next()
            && !policy.allow_multiple
            && absolute.any(|r| r.value != first.value)
        {
            return Err("conflicting absolute symbol requires the full diagnostic".into());
        }
        if definers.iter().any(|row| row.kind == 2) {
            return Err("mixed strong/absolute/COMMON selection needs its complete placement proof".into());
        }
        if policy.selects_common(&definers) {
            if alignment == 0 {
                return Err("COMMON alignment policy requires the full diagnostic".into());
            }
            let size = definers.iter().filter(|r| r.kind == 3).map(|r| u64::from(r.value)).max().unwrap();
            let names = spellings.get_or_init(|| {
                objects
                    .iter()
                    .flat_map(|((_, o), _)| {
                        o.symbols
                            .iter()
                            .filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL)
                            .map(|s| (name_key(o.symbol_name(&s)), o.symbol_name(&s).to_vec()))
                    })
                    .collect::<BTreeMap<_, _>>()
            });
            let spelling = names
                .get(&name)
                .cloned()
                .or_else(|| session.retained(key(state.generation.0, b"spelling", name)).map(|b| b.to_vec()))
                .ok_or("a selected COMMON has no proven spelling")?;
            if name_key(&spelling) != name {
                return Err("COMMON spelling identity differs from its binding".into());
            }
            rows.push((key(state.generation.0, b"spelling", name), spelling.clone()));
            common.push(plan::Request {
                key: name,
                name: spelling,
                size,
                alignment: alignment.max(size.next_power_of_two().clamp(1, 16)),
                before,
            });
        } else {
            let absolute = definers.iter().find(|r| r.kind == 1);
            values.push((name, absolute.map_or(Resolved::Gone, |r| Resolved::Absolute(u64::from(r.value)))));
            if let Some(before) = before {
                common_changes.push(bald_pe_incr_common::Change::Removed(before));
            }
        }
        rows.push((
            key(state.generation.0, b"definers", name),
            codec::encode_selection(alignment, &definers, &aligners),
        ));
    }
    // Update only after every owner, competing definition and directive proves.
    for ((owner, object), &digest) in objects.iter() {
        if changed.contains_key(owner) {
            state.objects[*owner].invariants = digest;
            let automatic = state.exports.as_deref().is_some_and(|exports| exports.automatic);
            state.objects[*owner].has_directives = bald_pe_incr_refs::policy::directs(object, automatic);
        }
    }
    Ok(Prepared {
        prior,
        values,
        common,
        common_changes,
        publics: Vec::new(),
        replay: Vec::new(),
        pending: Some(Pending::new(session, rows)),
    })
}
