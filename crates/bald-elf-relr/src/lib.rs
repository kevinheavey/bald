//! Encode ELF RELR relative-relocation tables: each entry is an address, or
//! a bitmap of the words after the previous address that also need one.

#![cfg_attr(all(kani, test), feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg(test)]
fn encode_relr(addrs: &mut [u64]) -> Vec<u64> {
    encode(addrs, WordSize::Eight)
}

/// The size of a RELR entry, and of the words it relocates: four bytes in an
/// ELFCLASS32 image, eight in an ELFCLASS64 one.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum WordSize {
    /// ELFCLASS32.
    Four,
    /// ELFCLASS64.
    Eight,
}

/// The RELR entries relocating every address in `addrs`, which is sorted in
/// place. Repeated addresses are encoded once. With four-byte entries
/// each bitmap covers 31 words and input addresses must fit in 32 bits.
///
/// # Panics
///
/// If an address is odd: RELR entries tell addresses from bitmaps by their
/// low bit.
pub fn encode(addrs: &mut [u64], word: WordSize) -> Vec<u64> {
    // Specialized per size, so slot arithmetic is a shift, not a division.
    match word {
        WordSize::Four => encode_words::<4>(SortedSites::sort(addrs)),
        WordSize::Eight => encode_words::<8>(SortedSites::sort(addrs)),
    }
}

/// Encode AArch64 authenticated RELR sites, which need only be even-addressed.
/// Bitmap entries still advance in eight-byte units. Different alignment
/// residues therefore start separate runs instead of sharing a bitmap.
/// `addrs` is sorted in place.
///
/// # Panics
///
/// If an address is odd.
pub fn encode_auth(addrs: &mut [u64]) -> Vec<u64> {
    addrs.sort_unstable();
    let mut out = Vec::new();
    let mut index = 0;
    while let Some(&base) = addrs.get(index) {
        assert_eq!(base & 1, 0, "AUTH RELR requires an even address");
        out.push(base);
        index += 1;
        while addrs.get(index) == Some(&base) {
            index += 1;
        }
        let Some(mut cursor) = base.checked_add(8) else {
            continue;
        };
        loop {
            let mut bitmap = 0u64;
            while let Some(&address) = addrs.get(index) {
                let Some(distance) = address.checked_sub(cursor) else {
                    break;
                };
                if distance >= 63 * 8 || !distance.is_multiple_of(8) {
                    break;
                }
                bitmap |= 1 << (distance / 8);
                index += 1;
            }
            if bitmap == 0 {
                break;
            }
            out.push((bitmap << 1) | 1);
            let Some(next) = cursor.checked_add(63 * 8) else {
                break;
            };
            cursor = next;
        }
    }
    out
}

mod sites;

use sites::SortedSites;
use window::Cursor;

// Expand the same control flow over concrete slices and over symbolic
// scans. The proof checks the invariant at each loop head and stops on
// a back edge, after checking preservation and strict progress.
macro_rules! encode_runs {
    ($input:ident, $out:ident, $width:ident $(, $proof:ident)?) => {
        loop {
            $(if $proof.outer(&mut $input, &mut $out) { return; })?
            let Some((base, mut window)) = $input.literal::<$width>() else { break };
            $out.push(base.get());
            loop {
                $(if $proof.inner(&mut $input, &mut $out, &mut window) { return; })?
                $input.fill(&mut window);
                let Some(entry) = window.flush() else { break };
                $out.push(entry);
            }
        }
    };
}

mod window;

#[inline(always)]
fn encode_words<const WORD: u64>(sites: SortedSites<'_>) -> Vec<u64> {
    let mut input = Cursor::new(sites);
    let mut out = Vec::new();
    encode_runs!(input, out, WORD);
    out
}

#[cfg(test)]
fn decode_relr32(words: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut cursor = 0u64;
    for &w in words {
        assert!(w <= u64::from(u32::MAX));
        if w & 1 == 0 {
            out.push(w);
            cursor = w + 4;
        } else {
            for b in 0..31 {
                if (w >> (b + 1)) & 1 != 0 {
                    out.push(cursor + b * 4);
                }
            }
            cursor += 31 * 4;
        }
    }
    out
}

#[cfg(test)]
fn decode_relr(words: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut cursor = 0u64;
    for &w in words {
        if w & 1 == 0 {
            cursor = w;
            out.push(cursor);
            cursor += 8;
        } else {
            let mut bits = w >> 1;
            let mut b = 0u64;
            while bits != 0 {
                if bits & 1 != 0 {
                    out.push(cursor + b * 8);
                }
                bits >>= 1;
                b += 1;
            }
            cursor += 63 * 8;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn size(word: u64) -> WordSize {
        if word == 4 { WordSize::Four } else { WordSize::Eight }
    }

    #[test]
    fn even_addresses_with_distinct_word_residues_roundtrip() {
        let mut addresses = [0x1000, 0x1002, 0x100a, 0x1012, 0x1014, 0x1100];
        for word in [4, 8] {
            let encoded = encode(&mut addresses, size(word));
            let mut decoded = if word == 4 { super::decode_relr32(&encoded) } else { decode_relr(&encoded) };
            decoded.sort_unstable();
            assert_eq!(decoded, addresses);
        }
    }

    fn roundtrip(mut addrs: Vec<u64>) {
        let mut sorted = addrs.clone();
        sorted.sort_unstable();
        sorted.dedup();
        let words = encode_relr(&mut addrs);
        let mut decoded = decode_relr(&words);
        decoded.sort_unstable();
        decoded.dedup();
        assert_eq!(decoded, sorted, "RELR roundtrip mismatch");
    }

    #[test]
    fn thirty_two_bit_words_cover_31_slots() {
        let mut v: Vec<u64> = (0..100).map(|i| 0x4000 + i * 4).collect();
        v.extend([0x9000, 0x9004, 0x20000]);
        let mut sorted = v.clone();
        sorted.sort_unstable();
        let words = encode(&mut v, size(4));
        assert_eq!(decode_relr32(&words), sorted);
        // 100 dense slots: a base plus four 31-slot bitmaps.
        assert_eq!(words.iter().filter(|w| **w & 1 == 1).count(), 4 + 1);
    }

    #[test]
    fn empty() {
        assert!(encode_relr(&mut []).is_empty());
    }

    #[test]
    fn single() {
        roundtrip(vec![0x4000]);
    }

    #[test]
    fn dense_run() {
        let v: Vec<u64> = (0..100).map(|i| 0x4000 + i * 8).collect();
        roundtrip(v.clone());
        let mut a = v;
        assert!(encode_relr(&mut a).len() < 10);
    }

    #[test]
    fn sparse() {
        roundtrip(vec![0x4000, 0x8000, 0x10000, 0x100000]);
    }

    #[test]
    fn gap_at_window_boundary() {
        let mut v = vec![0x4000];
        for k in 1..130u64 {
            v.push(0x4000 + k * 8);
        }
        v.push(0x4000 + 63 * 8);
        roundtrip(v);
    }

    #[test]
    fn shift_invariant_size() {
        let base = vec![0x4000, 0x4008, 0x4010, 0x9000, 0x9040, 0x20000];
        let mut a = base.clone();
        let n0 = encode_relr(&mut a).len();
        for shift in [0x1000u64, 0x100000, 0x8, 0x800000] {
            let mut b: Vec<u64> = base.iter().map(|x| x + shift).collect();
            assert_eq!(encode_relr(&mut b).len(), n0);
        }
    }

    #[test]
    fn long_mixed_runs_relocate_each_site_once_in_order_up_to_the_last_even_address() {
        for (width, limit) in [(4u64, u64::from(u32::MAX)), (8, u64::MAX)] {
            let last = limit - 1;
            let mut sites: Vec<_> = (0..=65_536).flat_map(|i| [i * width, i * width]).collect();
            // Near the ceiling a residue change ends a nonempty bitmap,
            // and a new literal resets a cursor already beyond the limit.
            let high = last - width * 8;
            sites.extend([high, high + width, high + width + 2, last - width, last, last]);
            sites.reverse();
            let mut expected = sites.clone();
            expected.sort_unstable();
            expected.dedup();
            let mut decoded = Vec::new();
            let mut cursor = 0u128;
            for entry in encode(&mut sites, size(width)) {
                assert!(entry <= limit);
                if entry & 1 == 0 {
                    decoded.push(entry);
                    cursor = u128::from(entry) + u128::from(width);
                } else {
                    assert_ne!(entry, 1);
                    for bit in 1..width * 8 {
                        if entry & (1 << bit) != 0 {
                            decoded.push(u64::try_from(cursor).unwrap());
                        }
                        cursor += u128::from(width);
                    }
                }
            }
            assert_eq!(decoded, expected);
        }
    }

    #[test]
    #[should_panic(expected = "is odd")]
    fn wrapped_bitmap_cursor_cannot_consume_an_odd_address() {
        let last = u64::MAX - 1;
        encode_relr(&mut [last - 8, last, u64::MAX]);
    }

    #[test]
    fn duplicate_addresses_encode_once() {
        roundtrip(vec![0x4000, 0x4000, 0x4008, 0x4008, 0x9000, 0x9000, 0x9000]);
        let mut v = vec![0x4000, 0x4000, 0x4004, 0x9000, 0x9000];
        let words = encode(&mut v, size(4));
        assert_eq!(decode_relr32(&words), [0x4000, 0x4004, 0x9000]);
    }

    #[test]
    fn unsorted_input() {
        roundtrip(vec![0x20000, 0x4000, 0x4010, 0x8000, 0x4008]);
    }

    #[test]
    fn always_smaller_than_rela_for_runs() {
        let mut v = Vec::new();
        for cluster in 0..50u64 {
            for k in 0..40u64 {
                v.push(0x10000 + cluster * 0x1000 + k * 8);
            }
        }
        let n = v.len();
        assert!(encode_relr(&mut v).len() * 8 < n * 24 / 4);
    }
}

/// State at the boundary between two encoder operations. Only the
/// cross-crate Kani harness may suspend and resume a bitmap this way.
#[cfg(kani)]
pub struct Encoding<const W: u64> {
    pub cursor: u64,
    pub mask: u64,
}

/// Concrete compare-and-reorder case for the permutation proof.
#[cfg(kani)]
pub fn sorted_pair(mut pair: [u64; 2]) -> [u64; 2] {
    let input = SortedSites::sort(&mut pair);
    [input.addresses()[0], input.addresses()[1]]
}
