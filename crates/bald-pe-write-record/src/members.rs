//! A lazily read archive member has its own spelling, even if another
//! member has the same one. Only the complete archive walk can tell these
//! apart. Keep the link's display names intact in diagnostics, maps and PDBs.
use bald_coff::CoffObject;
use bald_pe_write_plan::SharedMembers;
use rustc_hash::{FxHashMap, FxHashSet};

fn offsets(shared: &[SharedMembers]) -> FxHashMap<(&str, [u8; 16]), Option<u64>> {
    let mut entries = FxHashMap::default();
    for archive in shared {
        for &(digest, at) in &archive.offsets {
            let slot = entries.entry((archive.path.as_str(), digest)).or_insert(Some(at));
            // An archive can occur more than once. Two different headers
            // with the same digest leave no unique key.
            if *slot != Some(at) {
                *slot = None;
            }
        }
    }
    entries
}

/// Record shared names only when the digest locates each regular member
/// uniquely in its own archive. As in a walked archive, key these members
/// by header offset. Never use an offset to identify a rebuilt member:
/// invalidate that archive's change proof in both patch paths.
pub fn distinct(mut inputs: super::Inputs, objects: &[CoffObject<'_>], shared: &[usize]) -> Option<super::Inputs> {
    if shared.is_empty() {
        return Some(inputs);
    }
    let (archives, state, digests) = &mut inputs;
    let state = state.as_mut()?;
    let offsets = offsets(&archives.shared);
    let mut pinned = FxHashSet::default();
    for &i in shared {
        let object = objects.get(i)?;
        let path = object.name.get(..object.origin.archive_name_len() as usize)?;
        let at = (*offsets.get(&(path, *digests.get(i)?))?)?;
        state.objects.get_mut(i)?.name = format!("{path}(member at {at:#x})");
        pinned.insert(path);
    }
    // A real filename may itself look like an offset. A shared, indexed
    // name also rules out a per-member selection proof.
    let mut seen = FxHashSet::default();
    if !state.objects.iter().all(|o| seen.insert(&o.name))
        || archives.indexes.iter().any(|(path, ..)| pinned.contains(path.as_str()))
    {
        return None;
    }
    for (path, hash) in &mut archives.digests {
        if pinned.contains(path.as_str()) {
            *hash = [0; 16];
        }
    }
    state.archives.clone_from(&archives.digests);
    Some(inputs)
}

#[test]
fn shared_members_need_one_header_in_their_own_archive() {
    let repeated = || SharedMembers { path: "a".into(), offsets: vec![([1; 16], 12), ([2; 16], 24), ([2; 16], 48)] };
    let other = SharedMembers { path: "b".into(), offsets: vec![([1; 16], 66)] };
    let files = [repeated(), other, repeated()];
    let found = offsets(&files);
    assert_eq!(found[&("a", [1; 16])], Some(12));
    assert_eq!(found[&("a", [2; 16])], None);
    assert_eq!(found[&("b", [1; 16])], Some(66));
}
