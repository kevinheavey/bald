//! Deduplicate NUL-terminated strings, with those that end another sharing
//! its bytes. Debug strings are up to a third of a `-g` link's input.
use bald_par::Par;
use hashbrown::HashTable;
use rayon::prelude::*;

/// Input bytes that a thread reads at once.
const BATCH: usize = 1 << 18;
/// Tables that divide the strings by hash, one thread for each.
const SHARDS: usize = 64;

/// Where each string of an input starts, there and in the merged bytes.
pub type Offsets = Vec<(u64, u64)>;

/// Some of an input's strings, from `start` on.
struct Batch<'a> {
    start: u64,
    bytes: &'a [u8],
}

struct Found<'a> {
    /// Each string's start in the input and its shard, in order.
    strings: Vec<(u64, u8)>,
    /// Each shard's strings and their hashes, in order.
    shards: Vec<Vec<(u64, &'a [u8])>>,
}

/// The distinct strings of one shard, and the number of each batch's strings
/// among them.
type Unique<'a> = (Vec<&'a [u8]>, Vec<Vec<u32>>);

/// The merged bytes of `inputs`, and the offsets of each one's strings. Each
/// input is empty or ends with a NUL. The result does not depend on `par`.
pub fn merge(par: Option<&Par>, inputs: &[&[u8]]) -> (Vec<u8>, Vec<Offsets>) {
    let shards = if par.is_some() { SHARDS } else { 1 };
    let mut batches = Vec::new();
    // The batches of each input.
    let mut ends = Vec::with_capacity(inputs.len());
    for &input in inputs {
        cut(input, &mut batches);
        ends.push(batches.len());
    }
    let found = map(par, batches, |batch| find(&batch, shards));
    let tables = map(par, (0..shards).collect(), |shard| unique(&found, shard));
    // Number the shards' strings one after the other.
    let mut first = Vec::with_capacity(shards);
    let mut strings: Vec<&[u8]> = Vec::with_capacity(tables.iter().map(|(strings, _)| strings.len()).sum());
    for (unique, _) in &tables {
        first.push(strings.len());
        strings.extend_from_slice(unique);
    }
    let (bytes, placed) = bald_string_tail::lay_out(par, &strings, 0);
    let numbered = (found.into_iter().enumerate()).collect();
    let offsets =
        map(par, numbered, |(batch, found): (usize, Found<'_>)| place(&found.strings, batch, &tables, &first, &placed));
    (bytes, join(offsets, ends))
}

/// Cut an input into batches after strings.
fn cut<'a>(input: &'a [u8], batches: &mut Vec<Batch<'a>>) {
    let mut at = 0;
    while at < input.len() {
        let least = at + BATCH.min(input.len() - at);
        let end = least + bald_input_name::find_nul(&input[least - 1..]).expect("a final NUL");
        batches.push(Batch { start: at as u64, bytes: &input[at..end] });
        at = end;
    }
}

fn find<'a>(batch: &Batch<'a>, shards: usize) -> Found<'a> {
    let mut found = Found { strings: Vec::new(), shards: vec![Vec::new(); shards] };
    let mut at = 0;
    while at < batch.bytes.len() {
        let rest = &batch.bytes[at..];
        let string = &rest[..bald_input_name::find_nul(rest).expect("a final NUL")];
        let hash = bald_name_table::hash_bytes(string);
        // Tables use the low and the top bits.
        let shard = (hash >> 32) as usize % shards;
        found.strings.push((batch.start + at as u64, shard as u8));
        found.shards[shard].push((hash, string));
        at += string.len() + 1;
    }
    found
}

fn unique<'a>(found: &[Found<'a>], shard: usize) -> Unique<'a> {
    let mut table = HashTable::new();
    let mut strings = Vec::new();
    let mut ids = Vec::with_capacity(found.len());
    for batch in found {
        let batch = &batch.shards[shard];
        let mut numbers = Vec::with_capacity(batch.len());
        for &(hash, string) in batch {
            numbers.push(number(&mut table, &mut strings, hash, string));
        }
        ids.push(numbers);
    }
    (strings, ids)
}

/// The number of a string, which is new or one of `strings`.
#[inline]
fn number<'a>(table: &mut HashTable<(u64, u32)>, strings: &mut Vec<&'a [u8]>, hash: u64, string: &'a [u8]) -> u32 {
    let new = u32::try_from(strings.len()).expect("fewer than 2^32 strings");
    let known = |&(other, id): &(u64, u32)| other == hash && strings[id as usize] == string;
    let id = table.entry(hash, known, |&(hash, _)| hash).or_insert((hash, new)).get().1;
    if id == new {
        strings.push(string);
    }
    id
}

/// Where each string of a batch starts, there and in the merged bytes. `first`
/// has the number of each shard's first string, and `placed` where each is.
fn place(strings: &[(u64, u8)], batch: usize, tables: &[Unique<'_>], first: &[usize], placed: &[u64]) -> Offsets {
    let mut next = vec![0; tables.len()];
    let mut offsets = Vec::with_capacity(strings.len());
    for &(start, shard) in strings {
        let shard = usize::from(shard);
        let id = tables[shard].1[batch][next[shard]];
        next[shard] += 1;
        offsets.push((start, placed[first[shard] + id as usize]));
    }
    offsets
}

/// The offsets of each input's strings, from those of its batches.
fn join(mut offsets: Vec<Offsets>, ends: Vec<usize>) -> Vec<Offsets> {
    let mut joined = Vec::with_capacity(ends.len());
    let mut at = 0;
    for end in ends {
        let mut all = Vec::new();
        while at < end {
            let part = std::mem::take(&mut offsets[at]);
            if all.is_empty() {
                all = part;
            } else {
                all.extend_from_slice(&part);
            }
            at += 1;
        }
        joined.push(all);
    }
    joined
}

/// `f` of each of `items`, on the pool if there is one.
fn map<T: Send, R: Send>(par: Option<&Par>, items: Vec<T>, f: impl Fn(T) -> R + Send + Sync) -> Vec<R> {
    match par {
        Some(par) => par.into_iter(items).map(f).collect(),
        None => {
            let mut all = Vec::with_capacity(items.len());
            for item in items {
                all.push(f(item));
            }
            all
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With `FxHasher`, each was compared with all before it.
    #[test]
    fn strings_with_one_fx_hash_do_not_make_a_list() {
        // The second word cancels a constant of `FxHasher`'s, and with it the first.
        let string = |i: usize| {
            [format!("{i:08}").as_bytes(), &0xa409_3822_299f_31d0u64.to_le_bytes(), &[b'x'; 17], &[0]].concat()
        };
        let input: Vec<u8> = (0..300_000).flat_map(string).collect();
        let (bytes, offsets) = merge(None, &[&input, &input]);
        assert_eq!(bytes.len(), input.len());
        assert!(offsets[0] == offsets[1]);
    }

    #[test]
    fn a_pool_changes_neither_bytes_nor_offsets() {
        let mut inputs: Vec<Vec<u8>> = vec![Vec::new(); 9];
        for i in 0..200_000usize {
            let hash = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 44;
            let text = match i % 4 {
                0 => String::new(),
                1 => format!("prefix_{}_suffix", hash % 700),
                2 => format!("{}_suffix", hash % 70),
                _ => format!("{hash}"),
            };
            // One input of several batches, small ones and an empty one.
            let input = if i % 3 != 0 { 4 } else { [0, 1, 2, 3, 5, 6, 8][i % 7] };
            inputs[input].extend(text.bytes().chain([0]));
        }
        assert!(inputs[4].len() > 2 * BATCH && inputs[7].is_empty());
        let inputs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
        let (bytes, offsets) = merge(None, &inputs);
        assert!(bald_test_support_par::par(|par| merge(Some(par), &inputs)) == (bytes.clone(), offsets.clone()));
        for (input, offsets) in inputs.iter().zip(&offsets) {
            let mut at = 0;
            for &(start, target) in offsets {
                assert_eq!(start, at);
                let string = input[at as usize..].split_inclusive(|&byte| byte == 0).next().unwrap();
                assert_eq!(&bytes[target as usize..][..string.len()], string);
                at += string.len() as u64;
            }
            assert_eq!(at, input.len() as u64);
        }
    }
}
