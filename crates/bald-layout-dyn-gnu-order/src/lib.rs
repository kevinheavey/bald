//! The `.dynsym` order `.gnu.hash` needs: the hashed tail grouped by bucket.
//!
//! A GNU hash table's bucket names the first of a run of consecutive
//! dynamic symbols whose hashes fall in it, so with more than one bucket
//! the hashed tail (`symoffset` onward) must be ordered by bucket. lld
//! stable-sorts it that way; this does the same once every positional
//! table over `.dynsym` exists, and keeps them all in step.

use bald_elf_hash::{GnuHashShape, elf_hash_cstr, gnu_hash_cstr};
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_types::{CopyAlias, DynStringOffset, DynamicSymbolHash, DynsymMap};
#[cfg(not(all(test, kani)))]
use bald_par::Par;
use bald_parallel_write::SharedMut;
#[cfg(not(all(test, kani)))]
use rayon::prelude::*;
#[cfg(all(test, kani))]
use serial::{Collect, Par};

#[cfg(test)]
mod lookup;
#[cfg(all(test, kani))]
mod serial;

/// The positional tables over `.dynsym`, which index `i` reaches as
/// `dynsyms[i - 1]` for its first `dynsyms.len()` symbols and as an alias
/// after them, until this reorders the hashed tail.
pub struct DynsymTables<'a> {
    pub dynstr: &'a [u8],
    pub dynsyms: &'a mut Vec<GlobalId>,
    pub name_offsets: &'a mut Vec<DynStringOffset>,
    /// Empty, or one per symbol after the null one: globals, then aliases.
    pub hashes: &'a mut Vec<DynamicSymbolHash>,
    pub map: &'a mut DynsymMap,
    /// Copy aliases, whose `index` this assigns.
    pub aliases: &'a mut [CopyAlias],
    /// Empty, or one per symbol including the null one.
    pub versym: &'a mut Vec<u16>,
    /// The first hashed symbol.
    pub symoffset: DynamicSymbolId,
}

/// Number the copy aliases after the globals and, when `.gnu.hash` is
/// emitted with more than one bucket, stable-sort the hashed tail by bucket.
/// Sorting hashes every name, so it leaves `hashes` filled for the hash
/// tables' writer (the SysV hash only if `.hash` is emitted too).
pub fn order(par: &Par, tables: DynsymTables<'_>, gnu_hash_emitted: bool, sysv_hash_emitted: bool) {
    let DynsymTables { dynstr, dynsyms, name_offsets, hashes, map, aliases, versym, symoffset } = tables;
    let globals = dynsyms.len();
    for (position, alias) in aliases.iter_mut().enumerate() {
        alias.index = DynamicSymbolId::from_usize_unchecked(globals + 1 + position);
    }
    let first = symoffset.index() - 1;
    let hashed = globals - first + aliases.len();
    let shape = GnuHashShape::new(hashed as u32, 32);
    if !gnu_hash_emitted || shape.nbucket == 1 {
        return;
    }
    if hashes.is_empty() {
        let name_hashes = |offset: DynStringOffset| {
            let name = &dynstr[offset.index()..];
            DynamicSymbolHash::from((if sysv_hash_emitted { elf_hash_cstr(name) } else { 0 }, gnu_hash_cstr(name)))
        };
        *hashes = (par.iter(&**name_offsets).copied())
            .chain(par.iter(&*aliases).map(|alias| alias.name))
            .map(name_hashes)
            .collect();
    }
    let buckets: Vec<u32> = par.iter(&hashes[first..first + hashed]).map(|hash| hash.gnu % shape.nbucket).collect();
    if buckets.is_sorted() {
        return;
    }
    let entries = bucket_order(par, &buckets, shape.nbucket);

    // Renumber and gather every table in the new order; each slot depends
    // only on `entries`.
    let tail_globals = globals - first;
    let index_of = |k: usize| DynamicSymbolId::from_usize_unchecked(first + 1 + k);
    match map.dense_mut() {
        Some(dense) if rayon::current_num_threads() == 1 => {
            for (k, &position) in entries.iter().enumerate() {
                if let Some(&global) = old_global(dynsyms, first, tail_globals, position) {
                    dense[global.index()] = index_of(k);
                }
            }
        }
        Some(dense) => {
            let dense = SharedMut::new(dense);
            par.iter(&entries).enumerate().for_each(|(k, &position)| {
                if let Some(&global) = old_global(dynsyms, first, tail_globals, position) {
                    assert!(global.index() < dense.len());
                    // SAFETY: in bounds (checked above), and `.dynsym`
                    // lists each global once, so no two writers share a slot.
                    unsafe { dense.write(global.index(), index_of(k)) };
                }
            });
        }
        None => {
            for (k, &position) in entries.iter().enumerate() {
                if let Some(&global) = old_global(dynsyms, first, tail_globals, position) {
                    map.insert(global, index_of(k));
                }
            }
        }
    }
    permute(par, hashes, first, &entries);
    if !versym.is_empty() {
        permute(par, versym, first + 1, &entries);
    }
    if aliases.is_empty() {
        // Every hashed symbol is a global: permute their tails directly.
        permute(par, dynsyms, first, &entries);
        permute(par, name_offsets, first, &entries);
        return;
    }
    // A few copy aliases sit among the globals: take them out of the order,
    // then permute the globals' tails by what remains.
    let old_aliases = aliases.to_vec();
    let mut moved = aliases.iter_mut();
    let mut global_entries = Vec::with_capacity(tail_globals);
    for (k, &position) in entries.iter().enumerate() {
        if (position as usize) < tail_globals {
            global_entries.push(position);
        } else if let Some(alias) = moved.next() {
            *alias = old_aliases[position as usize - tail_globals];
            alias.index = index_of(k);
        }
    }
    permute(par, dynsyms, first, &global_entries);
    permute(par, name_offsets, first, &global_entries);
}

/// Reorder `table` from `start` so that slot `start + k` holds the old
/// `table[start + entries[k]]`, in one parallel pass.
fn permute<T: Copy + Send + Sync>(par: &Par, table: &mut Vec<T>, start: usize, entries: &[u32]) {
    let old = &*table;
    let mut new = Vec::new();
    par.iter(&old[..start])
        .copied()
        .chain(par.iter(entries).map(|&position| old[start + position as usize]))
        .chain(par.iter(&old[start + entries.len()..]).copied())
        .with_min_len(4096)
        .collect_into_vec(&mut new);
    *table = new;
}

/// The global at hashed-tail `position` before the reorder, unless the
/// position is a copy alias.
fn old_global(dynsyms: &[GlobalId], first: usize, tail_globals: usize, position: u32) -> Option<&GlobalId> {
    ((position as usize) < tail_globals).then(|| &dynsyms[first + position as usize])
}

/// The positions `0..buckets.len()` stably sorted by bucket, linear in
/// their number: a counting sort over coarse bucket groups, in parallel
/// over runs of positions, then one by bucket within each group.
fn bucket_order(par: &Par, buckets: &[u32], nbucket: u32) -> Vec<u32> {
    const GROUP_BITS: u32 = 8;
    const RUN: usize = 1 << 14;
    let bucket_bits = u32::BITS - nbucket.saturating_sub(1).leading_zeros();
    let shift = bucket_bits.saturating_sub(GROUP_BITS);
    let groups = (nbucket.saturating_sub(1) >> shift) as usize + 1;
    // Each run's count per group, turned into where its first entry goes:
    // group-major, then run order, so the scatter below is stable.
    let mut cursors: Vec<Vec<u32>> = (par.chunks(buckets, RUN)).map(|run| group_counts(run, shift, groups)).collect();
    let mut group_ends = Vec::with_capacity(groups);
    prefix_groups(&mut cursors, groups, &mut group_ends);
    let mut grouped = vec![0u32; buckets.len()];
    let out = SharedMut::new(&mut grouped);
    (par.chunks(buckets, RUN).zip(&mut cursors).enumerate()).for_each(|(index, (run, cursor))| {
        scatter_run(run, cursor, shift, index * RUN, |slot, position| {
            assert!(slot < out.len());
            // SAFETY: in bounds (checked above); the prefix sums give each
            // run its own slots in every group.
            unsafe { out.write(slot, position) };
        });
    });
    // With no low bucket bits left, the stable coarse scatter is final.
    if shift == 0 {
        return grouped;
    }
    // Within a group positions ascend; order them by bucket, stably.
    let mut slices = Vec::with_capacity(groups);
    let mut rest = grouped.as_mut_slice();
    let mut start = 0;
    for &end in &group_ends {
        let (group, tail) = rest.split_at_mut(end - start);
        slices.push(group);
        rest = tail;
        start = end;
    }
    (par.into_iter(slices).enumerate()).for_each(|(group, positions)| {
        fine_order(positions, buckets, group, shift);
    });
    grouped
}

#[inline(always)]
fn group_counts(run: &[u32], shift: u32, groups: usize) -> Vec<u32> {
    let mut counts = vec![0u32; groups];
    for &bucket in run {
        counts[(bucket >> shift) as usize] += 1;
    }
    counts
}

#[inline(always)]
fn scatter_run(run: &[u32], cursor: &mut [u32], shift: u32, start: usize, mut write: impl FnMut(usize, u32)) {
    for (offset, &bucket) in run.iter().enumerate() {
        let slot = &mut cursor[(bucket >> shift) as usize];
        write(*slot as usize, (start + offset) as u32);
        *slot += 1;
    }
}

#[inline(always)]
fn prefix_groups(cursors: &mut [Vec<u32>], groups: usize, group_ends: &mut Vec<usize>) {
    let mut next = 0u32;
    for group in 0..groups {
        for run in cursors.iter_mut() {
            let count = run[group];
            run[group] = next;
            next += count;
        }
        group_ends.push(next as usize);
    }
}

#[inline(always)]
fn fine_order(positions: &mut [u32], buckets: &[u32], group: usize, shift: u32) {
    let base = (group as u32) << shift;
    let mut starts = vec![0u32; (1usize << shift) + 1];
    for &position in positions.iter() {
        starts[(buckets[position as usize] - base) as usize + 1] += 1;
    }
    for bucket in 1..starts.len() {
        starts[bucket] += starts[bucket - 1];
    }
    let old = positions.to_vec();
    for position in old {
        let slot = &mut starts[(buckets[position as usize] - base) as usize];
        positions[*slot as usize] = position;
        *slot += 1;
    }
}

#[cfg(all(test, not(kani)))]
mod tests {
    #[test]
    fn permutation_preserves_prefixes_suffixes_and_chunk_boundaries() {
        for length in [0usize, 1, 7, 4095, 4096, 4097, 16385] {
            for prefix in [0, length / 2, length] {
                for suffix in [0, (length - prefix) / 2, length - prefix] {
                    let old: Vec<_> = (0..length).map(|i| (i as u64, !(i as u64))).collect();
                    let tail = length - prefix - suffix;
                    let entries: Vec<_> = (0..tail as u32).rev().collect();
                    let mut expected = old.clone();
                    expected[prefix..prefix + tail].reverse();
                    let mut actual = old;
                    bald_test_support_par::par(|par| super::permute(par, &mut actual, prefix, &entries));
                    assert_eq!(actual, expected);
                }
            }
        }
    }
    #[test]
    fn bucket_order_is_a_stable_sort_by_bucket() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for (count, nbucket) in [(0, 1), (7, 1), (40, 10), (5000, 1250), (100_000, 25_000)] {
            let buckets: Vec<u32> = (0..count)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    (state % u64::from(nbucket)) as u32
                })
                .collect();
            let mut expected: Vec<u32> = (0..count as u32).collect();
            expected.sort_by_key(|&position| buckets[position as usize]);
            assert_eq!(bald_test_support_par::par(|par| super::bucket_order(par, &buckets, nbucket)), expected);
        }
    }
    #[test]
    fn exact_coarse_buckets_stay_stable_across_scatter_runs() {
        for buckets in [1u32, 2, 127, 255, 256, 257] {
            for count in [0usize, 1, 16383, 16384, 16385, 32769] {
                let input: Vec<_> = (0..count).map(|i| ((i * 7919 + i / 13) % buckets as usize) as u32).collect();
                let mut expected: Vec<_> = (0..count as u32).collect();
                expected.sort_by_key(|&i| input[i as usize]);
                assert_eq!(bald_test_support_par::par(|par| super::bucket_order(par, &input, buckets)), expected);
            }
        }
    }
}

#[cfg(kani)]
mod proofs;
