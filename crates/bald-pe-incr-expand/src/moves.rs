//! Index entries llvm-lib moves between linked members. Its archive map
//! names each symbol's last definer, so a changed member that newly holds
//! a copy of an inline function takes that copy's entry from an unchanged
//! member, whose index digest then changes too. A full link fetches members
//! only for names something refers to undefined or roots, so moving names
//! nothing does (`inert`) between members it links selects alike.
use bald_coff::CoffObject;
use bald_pe_incr_archive::{ArchiveOffset, MemberKey, NameShare, rows};

#[derive(Clone, Copy)]
enum IndexChange {
    Gained,
    Lost,
}

impl IndexChange {
    /// Undo this change to recover the recorded digest.
    fn undo(self, sum: u64, share: NameShare) -> u64 {
        match self {
            Self::Gained => sum.wrapping_sub(share.0),
            Self::Lost => sum.wrapping_add(share.0),
        }
    }
}

use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};

/// More candidates than this are not tried in every combination.
const MOST: usize = 12;

/// What the changed objects (by index in `state.objects`) define, and
/// what they refer to undefined, by name key.
pub struct Changed {
    defined: Vec<(usize, FxHashSet<u128>)>,
    undefined: FxHashSet<u128>,
}

impl Changed {
    pub fn new(par: &bald_par::Par, found: &[(usize, &[u8])]) -> Option<Self> {
        use rayon::prelude::*;
        let parsed: Vec<_> = par
            .iter(found)
            .map(|&(index, data)| {
                let object = CoffObject::parse(String::new(), data).ok()?;
                let (mut defined, mut undefined) = (FxHashSet::default(), Vec::new());
                for symbol in object.symbols.iter() {
                    let key = || name_key(object.symbol_name(&symbol));
                    match (symbol.section_number, symbol.storage_class) {
                        (n, IMAGE_SYM_CLASS_EXTERNAL) if n > 0 => {
                            defined.insert(key());
                        }
                        (0, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) => undefined.push(key()),
                        _ => {}
                    }
                }
                Some(((index, defined), undefined))
            })
            .collect::<Option<_>>()?;
        let (defined, undefined): (Vec<_>, Vec<_>) = parsed.into_iter().unzip();
        Some(Changed { defined, undefined: undefined.into_iter().flatten().collect() })
    }
}

/// Whether nothing may fetch a member for the name: the full link found
/// nothing referring to it undefined nor rooting it (`State::any_comdats`'
/// second plane), objects earlier patches laid out that this one does not
/// do not (`State::undefined`), and the changed objects do not now.
fn inert(state: &State, key: u128, changed: &Changed) -> bool {
    let in_patch = |o: u32| changed.defined.iter().any(|(index, _)| *index == o as usize);
    let start = state.undefined.partition_point(|r| r.0 < key);
    let earlier = state.undefined[start..].iter().take_while(|r| r.0 == key).all(|r| in_patch(r.1));
    let words = state.names.len().div_ceil(64);
    let plane = state.any_comdats.len() >= 2 * words
        && state.names.search(key).is_ok_and(|at| state.any_comdats[words + at / 64] >> (at % 64) & 1 == 1);
    plane && earlier && !changed.undefined.contains(&key)
}

/// For each linked, unchanged member of the rebuilt archive `path` among
/// `members` (members whose index digest changed): the names it gained or
/// lost, if all are inert and they account for its digest change exactly.
/// Returns the members so explained and the names moved, or `None` if any
/// such member is not.
pub fn explain(
    state: &State,
    (path, archive): (&str, &bald_coff_archive::Archive<'_>),
    (old, new): (&bald_pe_incr_archive::Members, &bald_pe_incr_archive::Members),
    unpatched: &FxHashSet<MemberKey>,
    changed: &Changed,
) -> Option<(FxHashSet<MemberKey>, Vec<u128>)> {
    let old: FxHashMap<MemberKey, u64> = rows(old).collect();
    let new: FxHashMap<MemberKey, u64> = rows(new).collect();
    let linked: FxHashMap<&str, usize> =
        state.objects.iter().enumerate().map(|(index, object)| (object.name.as_str(), index)).collect();
    // The changed objects that are this archive's members, by offset: their
    // object index and what they define now.
    let mut patched: FxHashMap<ArchiveOffset, (u32, &FxHashSet<u128>)> = FxHashMap::default();
    for (index, defined) in &changed.defined {
        let member = state.objects[*index].name.strip_prefix(path).and_then(|m| m.strip_prefix('('));
        let Some(member) = member.and_then(|m| m.strip_suffix(')')) else {
            continue;
        };
        let at = archive.names.iter().position(|name| name.as_ref() == member)?;
        patched.insert(ArchiveOffset(archive.members[at].0), (u32::try_from(*index).ok()?, defined));
    }
    let provider: FxHashMap<&[u8], ArchiveOffset> =
        archive.index.iter().map(|&(name, offset)| (name, ArchiveOffset(offset))).collect();
    let mut indexed: FxHashMap<_, FxHashSet<&[u8]>> = FxHashMap::default();
    for &(name, offset) in &archive.index {
        indexed.entry(offset).or_default().insert(name);
    }
    let unindexed = FxHashSet::default();
    let mut explained = FxHashSet::default();
    let mut moved = Vec::new();
    for ((offset, member), name) in archive.members.iter().zip(&archive.names) {
        let key = bald_pe_incr_archive::member_key(name);
        if !unpatched.contains(&key) || name.is_empty() || !linked.contains_key(format!("{path}({name})").as_str()) {
            continue;
        }
        let (Some(&was), Some(&now)) = (old.get(&key), new.get(&key)) else {
            return None;
        };
        let bald_coff_archive::Member::Coff(body) = member else {
            return None;
        };
        let object = CoffObject::parse(name.to_string(), body).ok()?;
        let entries = indexed.get(offset).unwrap_or(&unindexed);
        // (share, key, change): names whose last definer a changed member's
        // new definitions may have changed.
        let mut candidates: Vec<(NameShare, u128, IndexChange)> = Vec::new();
        for symbol in object.symbols.iter() {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                continue;
            }
            let bytes = object.symbol_name(&symbol);
            let k = name_key(bytes);
            let share = bald_pe_incr_archive::name_share(bytes);
            let lost = !entries.contains(bytes)
                && provider.get(bytes).and_then(|p| patched.get(p)).is_some_and(|&(oi, defined)| {
                    defined.contains(&k) && bald_pe_incr_live_users::uses(state, k, oi) != Some(true)
                });
            let gained = entries.contains(bytes)
                && patched.values().any(|&(oi, defined)| {
                    !defined.contains(&k) && bald_pe_incr_live_users::uses(state, k, oi) == Some(true)
                });
            if lost {
                candidates.push((share, k, IndexChange::Lost));
            } else if gained {
                candidates.push((share, k, IndexChange::Gained));
            }
        }
        candidates.dedup_by_key(|c| c.1);
        if candidates.len() > MOST {
            return None;
        }
        // The combination whose shares take the digest back to the old one.
        let wanted = was.wrapping_sub(now);
        let subset = (0u32..1 << candidates.len()).find(|&subset| {
            let sum = (candidates.iter().enumerate())
                .filter(|(bit, _)| subset >> bit & 1 != 0)
                .fold(0u64, |sum, (_, &(share, _, change))| change.undo(sum, share));
            sum == wanted
        })?;
        let names: Vec<u128> =
            (candidates.iter().enumerate()).filter(|(bit, _)| subset >> bit & 1 != 0).map(|(_, c)| c.1).collect();
        if names.is_empty() || !names.iter().all(|&k| inert(state, k, changed)) {
            return None;
        }
        explained.insert(key);
        moved.extend(names);
    }
    Some((explained, moved))
}

#[test]
fn digest_changes_are_inverse_even_across_wraparound() {
    let share = NameShare(12);
    assert_eq!(IndexChange::Lost.undo(IndexChange::Gained.undo(3, share), share), 3);
    assert_eq!(IndexChange::Lost.undo(0, share), 12);
}
