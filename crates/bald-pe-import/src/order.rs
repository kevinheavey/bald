//! Order DLL groups without sorting every provider key across DLLs, as a
//! global stable sort would. Equal symbols must have equal provider keys.
use super::{DllKey, Needed};
use bstr::ByteSlice;
use rustc_hash::FxHashMap;

struct Group<K> {
    minimum: K,
    first: u32,
    count: u32,
    slot: usize,
}

/// Preserve the first representative of the global stable provider-key sort.
/// `key` must consistently return the selected provider's key for a symbol.
pub fn sort<K: Copy + Ord>(needed: &mut [Needed], key: impl Fn(&[u8]) -> K) {
    let Some(mut permutation) = permutation(needed, &key) else {
        needed.sort_by_cached_key(|import| key(import.symbol.as_slice()));
        return;
    };
    for sorted in 0..needed.len() {
        let mut original = permutation[sorted] as usize;
        while original < sorted {
            original = permutation[original] as usize;
        }
        permutation[sorted] = original as u32;
        needed.swap(sorted, original);
    }
    // GNU's plan keeps each now contiguous DLL group's order: sort the rest
    // of each group after its first minimum, as the global sort would.
    for group in needed.chunk_by_mut(|a, b| a.dll.eq_ignore_ascii_case(&b.dll)) {
        group[1..].sort_by_cached_key(|import| key(import.symbol.as_slice()));
    }
}

fn permutation<K: Copy + Ord>(needed: &[Needed], key: &impl Fn(&[u8]) -> K) -> Option<Vec<u32>> {
    if needed.len() < 64 || needed.len() > u32::MAX as usize {
        return None;
    }
    // Bound sparse group metadata below the scratch saved by the linear
    // permutation. Dense DLL sets retain the exact full-key sort.
    let limit = needed.len() / 64;
    let mut indices = FxHashMap::default();
    let mut groups = Vec::<Group<K>>::new();
    let mut memberships = Vec::with_capacity(needed.len());
    for (at, import) in needed.iter().enumerate() {
        let candidate = key(import.symbol.as_slice());
        let next = groups.len();
        let slot = *indices.entry(DllKey(import.dll.as_bstr())).or_insert(next);
        if slot == next {
            if next == limit {
                return None;
            }
            groups.push(Group { minimum: candidate, first: at as u32, count: 0, slot });
        }
        let group = &mut groups[slot];
        group.count += 1;
        if candidate < group.minimum {
            group.minimum = candidate;
            group.first = at as u32;
        }
        memberships.push(slot as u32);
    }
    groups.sort_unstable_by(|a, b| a.minimum.cmp(&b.minimum).then_with(|| a.first.cmp(&b.first)));
    let mut cursors = vec![(0u32, 0u32); groups.len()];
    let mut permutation = vec![0; needed.len()];
    let mut start = 0;
    for group in groups {
        permutation[start as usize] = group.first;
        cursors[group.slot] = (start + 1, group.first);
        start += group.count;
    }
    for (at, slot) in memberships.into_iter().enumerate() {
        let (cursor, first) = &mut cursors[slot as usize];
        if at as u32 != *first {
            permutation[*cursor as usize] = at as u32;
            *cursor += 1;
        }
    }
    Some(permutation)
}
