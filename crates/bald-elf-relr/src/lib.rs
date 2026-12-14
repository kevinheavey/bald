//! Encode ELF RELR relative-relocation tables: each entry is an address, or
//! a bitmap of the words after the previous address that also need one.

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
/// place. With four-byte entries each bitmap covers 31 words rather than
/// 63, and every returned value fits in four bytes.
///
/// # Panics
///
/// If an address is odd: RELR entries tell addresses from bitmaps by their
/// low bit.
pub fn encode(addrs: &mut [u64], word: WordSize) -> Vec<u64> {
    // Specialized per size, so slot arithmetic is a shift, not a division.
    match word {
        WordSize::Four => encode_words::<4>(addrs),
        WordSize::Eight => encode_words::<8>(addrs),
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

// The cursor is the first bitmap slot, modulo 2^64. If it wraps after
// a literal or bitmap, the remaining sorted sites are all near u64::MAX.
// Their distance from the wrapped cursor is too large for another slot.
#[derive(Clone, Copy)]
struct Window<const WORD: u64> {
    cursor: u64,
    bitmap: u64,
}

// One step over the literal's equal run, at any input position.
#[inline(always)]
fn after_duplicate(base: u64, candidate: Option<&u64>, at: usize) -> Option<usize> {
    (candidate == Some(&base)).then(|| at + 1)
}

impl<const WORD: u64> Window<WORD> {
    const SLOTS: u64 = WORD * 8 - 1;

    #[inline(always)]
    fn new(cursor: u64) -> Self {
        Self { cursor, bitmap: 0 }
    }

    #[inline(always)]
    fn literal(addrs: &[u64], i: usize) -> (u64, usize, Self) {
        let base = addrs[i];
        assert_eq!(base & 1, 0, "RELR address {base:#x} is odd");
        // Repeated literals precede the first slot. Later repeats land
        // on a bit already set and are consumed by insert.
        let mut next = i + 1;
        while let Some(after) = after_duplicate(base, addrs.get(next), next) {
            next = after;
        }
        (base, next, Self::new(base.wrapping_add(WORD)))
    }

    #[inline(always)]
    fn insert(&mut self, address: u64, index: &mut usize) -> bool {
        // Rotate the byte distance into a slot index. Misalignment moves
        // a low bit to the top, so one comparison rejects both gaps and
        // changes of residue. A site below the cursor wraps to a large
        // distance because it follows the previous site in sorted order.
        let bit = address.wrapping_sub(self.cursor).rotate_right(WORD.trailing_zeros());
        if bit >= Self::SLOTS {
            return false;
        }
        self.bitmap |= 1u64 << bit;
        *index += 1;
        true
    }

    #[inline(always)]
    fn flush(&mut self) -> Option<u64> {
        if self.bitmap == 0 {
            return None;
        }
        let entry = (self.bitmap << 1) | 1;
        *self = Self::new(self.cursor.wrapping_add(Self::SLOTS * WORD));
        Some(entry)
    }
}

#[inline(always)]
fn encode_words<const WORD: u64>(addrs: &mut [u64]) -> Vec<u64> {
    addrs.sort_unstable();
    let mut out = Vec::new();
    let mut i = 0;
    while i < addrs.len() {
        let (base, next, mut window) = Window::<WORD>::literal(addrs, i);
        out.push(base);
        i = next;
        loop {
            // Try two sites per loop back edge. Each insertion still
            // stops independently at a gap, a residue change or EOF.
            while let Some(&address) = addrs.get(i) {
                if !window.insert(address, &mut i) {
                    break;
                }
                let Some(&next) = addrs.get(i) else { break };
                if !window.insert(next, &mut i) {
                    break;
                }
            }
            let Some(entry) = window.flush() else { break };
            out.push(entry);
        }
    }
    out
}

#[cfg(kani)]
mod induction;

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
