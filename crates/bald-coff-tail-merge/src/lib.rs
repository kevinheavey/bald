//! COFF string-table tail merging: a name that ends another shares its
//! bytes, as lld-link's string table builder lays them out.

use bstr::ByteSlice as _;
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
    let mut names = Vec::new();
    let mut at = 4;
    for name in bytes[4..].split_str(b"\0").filter(|name| !name.is_empty()) {
        names.push(name_key(name, at, names.len()));
        at += name.len() + 1;
    }
    par.sort_unstable_by(&mut names, |a, b| compare(bytes, a, b));
    pack(bytes, names)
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

#[cfg(kani)]
mod proofs;
