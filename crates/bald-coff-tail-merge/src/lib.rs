//! COFF string-table tail merging: a name that ends another shares its
//! bytes, as lld-link's string table builder lays them out.

use bstr::ByteSlice as _;
use rayon::prelude::*;
use std::cmp::Ordering;

/// The table `bytes` (a 4-byte size, then NUL-terminated names) with each
/// name stored once and names that end another name sharing its tail, and
/// each name's new offset in table order.
pub fn merge_strings(par: &bald_par::Par, bytes: &[u8]) -> (Vec<u8>, Vec<u32>) {
    if bytes.len() == 4 {
        return (bytes.to_vec(), Vec::new());
    }
    // A numeric suffix key compares the first eight reversed bytes at once.
    // Equal keys compare only the prefix before those already-equal bytes.
    let mut names = keyed_names(par, bytes);
    par.sort_unstable_by(&mut names, |a, b| compare(bytes, a, b));
    if names.len() <= PACKED_AT_ONCE { pack(bytes, names) } else { pack_in_runs(par, bytes, &names) }
}

/// Names that one thread packs.
const PACKED_AT_ONCE: usize = 1 << 15;

/// Each name's key, numbered in table order.
fn keyed_names(par: &bald_par::Par, bytes: &[u8]) -> Vec<Name> {
    const CHUNK: usize = 1 << 18;
    let mut ends = vec![4];
    while let Some(&start) = ends.last()
        && start < bytes.len()
    {
        let next = (start + CHUNK).min(bytes.len());
        ends.push(bytes[next..].find_byte(0).map_or(bytes.len(), |at| next + at + 1));
    }
    let mut parts: Vec<Vec<Name>> = par
        .windows(&ends, 2)
        .map(|range| {
            let mut names = Vec::new();
            let mut at = range[0];
            for name in bytes[range[0]..range[1]].split_str(b"\0").filter(|name| !name.is_empty()) {
                names.push(name_key(name, at, names.len()));
                at += name.len() + 1;
            }
            names
        })
        .collect();
    let mut first = 0;
    for names in &mut parts {
        names.iter_mut().for_each(|name| name.3 += first);
        first += names.len() as u32;
    }
    bald_parallel_write::par_flatten(par, parts)
}

/// `pack` of sorted names, in runs that each start with a name which does
/// not end the one before it, and so shares no earlier name's bytes. (If it
/// ended any earlier name, it would end every name sorted between them.)
fn pack_in_runs(par: &bald_par::Par, bytes: &[u8], names: &[Name]) -> (Vec<u8>, Vec<u32>) {
    let text = |name: &Name| &bytes[name.1 as usize..name.1 as usize + name.2 as usize];
    let mut starts = vec![0];
    let mut at = PACKED_AT_ONCE;
    while at < names.len() {
        if text(&names[at - 1]).ends_with(text(&names[at])) {
            at += 1;
        } else {
            starts.push(at);
            at += PACKED_AT_ONCE;
        }
    }
    starts.push(names.len());
    let runs: Vec<(Vec<u8>, Vec<u32>)> = par
        .windows(&starts, 2)
        .map(|range| {
            let run = &names[range[0]..range[1]];
            pack(bytes, run.iter().zip(0..).map(|(&(key, at, length, _), id)| (key, at, length, id)).collect())
        })
        .collect();
    let mut offsets = vec![0; names.len()];
    // Each run's table has room for the size of its own.
    let mut base = 0;
    for (range, (strings, placed)) in starts.windows(2).zip(&runs) {
        for (name, offset) in names[range[0]..range[1]].iter().zip(placed) {
            offsets[name.3 as usize] = base + offset;
        }
        base += strings.len() as u32 - 4;
    }
    let mut parts = Vec::with_capacity(runs.len());
    for (at, (mut strings, _)) in runs.into_iter().enumerate() {
        if at != 0 {
            strings.drain(..4);
        }
        parts.push(strings);
    }
    (bald_parallel_write::par_flatten(par, parts), offsets)
}

type Name = (u64, u32, u32, u32);

#[inline(always)]
fn name_key(name: &[u8], at: usize, id: usize) -> Name {
    let mut suffix = [0; 8];
    let kept = name.len().min(8);
    suffix[8 - kept..].copy_from_slice(&name[name.len() - kept..]);
    (u64::from_le_bytes(suffix), at as u32, name.len() as u32, id as u32)
}

#[inline(always)]
fn compare(bytes: &[u8], a: &Name, b: &Name) -> Ordering {
    b.0.cmp(&a.0).then_with(|| {
        let a = &bytes[a.1 as usize..a.1 as usize + (a.2 as usize).saturating_sub(8)];
        let b = &bytes[b.1 as usize..b.1 as usize + (b.2 as usize).saturating_sub(8)];
        reversed_cmp(b, a)
    })
}

#[inline(always)]
fn pack(bytes: &[u8], names: Vec<Name>) -> (Vec<u8>, Vec<u32>) {
    let mut strings = Vec::with_capacity(bytes.len());
    strings.resize(4, 0);
    let mut offsets = vec![0; names.len()];
    let mut previous: &[u8] = &[];
    let mut start = 0;
    for (_, source, length, id) in names {
        let name = &bytes[source as usize..source as usize + length as usize];
        let offset = if previous.ends_with(name) {
            start + previous.len() - name.len()
        } else {
            start = strings.len();
            previous = name;
            strings.extend_from_slice(name);
            strings.push(0);
            start
        };
        offsets[id as usize] = offset as u32;
    }
    (strings, offsets)
}

/// `a` and `b` compared from their last byte back, as reversed byte
/// sequences, eight bytes at a time. Rust symbol names share long tails (a
/// ripgrep link's 25,000 names have 3,700 distinct last eight bytes).
fn reversed_cmp(a: &[u8], b: &[u8]) -> Ordering {
    let (mut a, mut b) = (a, b);
    // Eight bytes from each end at once: the last byte is most significant.
    while let (Some((a_rest, a_word)), Some((b_rest, b_word))) = (a.split_last_chunk::<8>(), b.split_last_chunk::<8>())
    {
        match u64::from_le_bytes(*a_word).cmp(&u64::from_le_bytes(*b_word)) {
            Ordering::Equal => (a, b) = (a_rest, b_rest),
            order @ (Ordering::Less | Ordering::Greater) => return order,
        }
    }
    // Under eight bytes left on one side: no name holds NUL, so padding with
    // it orders the shorter side first, as a shorter sequence does.
    let word = |rest: &[u8]| {
        let tail = &rest[rest.len().saturating_sub(8)..];
        let mut word = [0; 8];
        word[8 - tail.len()..].copy_from_slice(tail);
        u64::from_le_bytes(word)
    };
    word(a).cmp(&word(b)).then_with(|| a.len().cmp(&b.len()))
}

#[cfg(test)]
mod tests {
    /// Tables of several runs: every name is found at its offset, and the
    /// layout is the one that packing them all at once gives.
    #[test]
    fn runs_match_one_packing() {
        let mut bytes = vec![0; 4];
        let mut names: Vec<Vec<u8>> = Vec::new();
        for i in 0..120_000u64 {
            let hash = i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40;
            // Long runs that share one owner's tail, repeats and others.
            let name = match i % 3 {
                0 => "x".repeat(1 + (hash % 90) as usize),
                1 => format!("{:x}_common_tail", hash % 5000),
                _ => format!("{hash:x}"),
            };
            bytes.extend(name.as_bytes());
            bytes.push(0);
            names.push(name.into_bytes());
        }
        let ((strings, offsets), once) = bald_test_support_par::par(|par| {
            let mut sorted = super::keyed_names(par, &bytes);
            sorted.sort_unstable_by(|a, b| super::compare(&bytes, a, b));
            (super::merge_strings(par, &bytes), super::pack(&bytes, sorted))
        });
        assert!(strings == once.0);
        assert_eq!(offsets.len(), names.len());
        for (name, &at) in names.iter().zip(&offsets) {
            assert_eq!(&strings[at as usize..][..name.len()], name);
            assert_eq!(strings[at as usize + name.len()], 0);
        }
    }

    #[test]
    fn reversed_order_matches_a_reversed_byte_comparison() {
        let names: [&[u8]; 12] = [
            b"",
            b"a",
            b"ab",
            b"b",
            b"xab",
            b"abcdefgh",
            b"zabcdefgh",
            b"bcdefgh",
            b"0123456789abcdefgh",
            b"1123456789abcdefgh",
            b"23456789abcdefgh",
            b"abcdefghabcdefghabcdefgh",
        ];
        for a in names {
            for b in names {
                assert_eq!(super::reversed_cmp(a, b), a.iter().rev().cmp(b.iter().rev()), "{a:?} {b:?}");
            }
        }
    }
}
