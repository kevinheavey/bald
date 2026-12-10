#![cfg(kani)]

use bald_elf_relr::{WordSize, encode};

#[kani::proof]
#[kani::unwind(3)]
fn two_elf64_places_are_encoded_once_in_loader_order() {
    let (a, b): (u64, u64) = kani::any();
    kani::assume(a & 1 == 0 && b & 1 == 0);
    let (first, last) = (a.min(b), a.max(b));
    let words = encode(&mut [a, b], WordSize::Eight);
    assert_eq!(words[0], first);
    if first == last {
        assert_eq!(words.len(), 1);
        return;
    }
    assert_eq!(words.len(), 2);
    let distance = last - first;
    if distance.is_multiple_of(8) && distance <= 63 * 8 {
        // Bit n of the entry (n >= 1) names the nth word after first.
        assert_eq!(words[1], 1 | (1u64 << (distance / 8)));
    } else {
        assert_eq!(words[1], last);
    }
}

// The window fixture is already ordered. Check that precondition in place of
// exploring the standard library sort a second time.
#[allow(dead_code, reason = "called through kani::stub")]
fn already_sorted<T: Ord>(places: &mut [T]) {
    assert_eq!(places.len(), 3);
    assert!(places[0] <= places[1] && places[1] <= places[2]);
}

#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, already_sorted)]
#[kani::unwind(3)]
fn adjacent_bitmaps_use_consecutive_63_word_windows() {
    let (first, second): (u8, u8) = kani::any();
    kani::assume(first < 63 && second < 63);
    let base = 0x1002; // All three addresses share this nonzero word residue.
    let mut places = [base, base + 8 * (1 + u64::from(first)), base + 8 * (64 + u64::from(second))];
    let words = encode(&mut places, WordSize::Eight);
    assert_eq!(words.len(), 3);
    assert_eq!(words[0], base);
    assert_eq!(words[1], 1 | (2u64 << first));
    assert_eq!(words[2], 1 | (2u64 << second));
}
