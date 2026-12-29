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
    /// Each string's start in the input, and its shard where its place goes
    /// later, in order.
    strings: Offsets,
    /// Each shard's strings and their hashes, in order.
    shards: Vec<Vec<(u64, &'a [u8])>>,
}

/// The merged bytes of `inputs`, and the offsets of each one's strings. Each
/// input is empty or ends with a NUL. The result does not depend on `par`.
pub fn merge(par: Option<&Par>, inputs: &[&[u8]]) -> (Vec<u8>, Vec<Offsets>) {
    let shards = if par.is_some() { SHARDS } else { 1 };
    let mut batches = Vec::new();
    // The batches of each input.
    let mut ends = Vec::with_capacity(inputs.len());
    for &input in inputs {
        let mut at = 0;
        while at < input.len() {
            let least = at + BATCH.min(input.len() - at);
            let end = least + bald_input_name::find_nul(&input[least - 1..]).expect("a final NUL");
            batches.push(Batch { start: at as u64, bytes: &input[at..end] });
            at = end;
        }
        ends.push(batches.len());
    }
    let found = map(par, batches, |batch| find(&batch, shards));
    let tables = map(par, (0..shards).collect(), |shard| {
        unique(found.len(), found.iter().map(|batch| batch.shards[shard].as_slice()))
    });
    // Number the shards' strings one after the other.
    let mut first = Vec::with_capacity(shards);
    let mut strings: Vec<&[u8]> = Vec::with_capacity(tables.iter().map(|(strings, _)| strings.len()).sum());
    for (unique, _) in &tables {
        first.push(strings.len());
        strings.extend(unique);
    }
    let (bytes, placed) = bald_string_tail::lay_out(par, &strings, 0);
    let numbered = (found.into_iter().enumerate()).collect();
    let mut parts = map(par, numbered, |(batch, found): (usize, Found<'_>)| {
        let mut next: Vec<_> = tables.iter().map(|(_, ids)| ids[batch].iter()).collect();
        // The place of each string goes where its shard was.
        let mut rows = found.strings;
        for row in &mut rows {
            let shard = row.1 as usize;
            let id = next[shard].next().expect("an ID for each string");
            row.1 = placed[first[shard] + *id as usize];
        }
        rows
    })
    .into_iter();
    let mut offsets = Vec::with_capacity(ends.len());
    let mut start = 0;
    for end in ends {
        let mut all = Vec::new();
        if start < end {
            all = parts.next().expect("a part for each batch");
            for _ in start + 1..end {
                all.extend(parts.next().expect("a part for each batch"));
            }
        }
        offsets.push(all);
        start = end;
    }
    (bytes, offsets)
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
        found.strings.push((batch.start + at as u64, shard as u64));
        found.shards[shard].push((hash, string));
        at += string.len() + 1;
    }
    found
}

/// The distinct strings of one shard, and the number of each batch's strings
/// among them. There are `count` batches.
fn unique<'a, 'f>(count: usize, batches: impl Iterator<Item = &'f [(u64, &'a [u8])]>) -> (Vec<&'a [u8]>, Vec<Vec<u32>>)
where
    'a: 'f,
{
    let mut table: HashTable<(u64, u32)> = HashTable::new();
    let mut strings: Vec<&[u8]> = Vec::new();
    let mut ids = Vec::with_capacity(count);
    for batch in batches {
        ids.push(number(batch, &mut table, &mut strings));
    }
    (strings, ids)
}

/// The numbers of a batch's strings among `strings`, which gets the new ones.
fn number<'a>(batch: &[(u64, &'a [u8])], table: &mut HashTable<(u64, u32)>, strings: &mut Vec<&'a [u8]>) -> Vec<u32> {
    let mut ids = Vec::with_capacity(batch.len());
    for &(hash, string) in batch {
        let known = |&(other, id): &(u64, u32)| other == hash && strings[id as usize] == string;
        let entry = table.entry(hash, known, |&(hash, _)| hash);
        let new = u32::try_from(strings.len()).expect("fewer than 2^32 strings");
        let id = entry.or_insert((hash, new)).get().1;
        if id == new {
            strings.push(string);
        }
        ids.push(id);
    }
    ids
}

/// `f` of each of `items`, on the pool if there is one.
fn map<T: Send, R: Send>(par: Option<&Par>, items: Vec<T>, f: impl Fn(T) -> R + Send + Sync) -> Vec<R> {
    match par {
        Some(par) => par.into_iter(items).map(f).collect(),
        None => items.into_iter().map(f).collect(),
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
