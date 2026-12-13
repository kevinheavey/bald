#![cfg(kani)]
#![feature(allocator_api, vec_push_within_capacity)]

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
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(5)]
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

// Decode only set bits. A 32-bit bitmap always advances the loader by
// 31 words, including clear slots after its final set bit.
#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, already_sorted)]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(5)]
fn elf32_loader_recovers_exactly_three_sites() {
    let (a, b, c): (u32, u32, u32) = kani::any();
    kani::assume(a < b && b < c && (a | b | c) & 3 == 0);
    // At least one pair can share a bitmap run. This limits the number
    // of direct entries to two, even with a gap on either side.
    kani::assume(b - a <= 124 || c - b <= 124);
    let expected = [u64::from(a), u64::from(b), u64::from(c)];
    let mut places = expected;
    let words = encode(&mut places, WordSize::Four);
    assert_eq!(words[0], expected[0]);
    let mut next = 1;
    let mut cursor = words[0] + 4;
    for &entry in &words[1..] {
        assert!(entry <= u64::from(u32::MAX));
        if entry & 1 == 0 {
            assert_eq!(entry, expected[next]);
            next += 1;
            cursor = entry + 4;
        } else {
            let mut bits = (entry as u32) >> 1;
            assert!(bits != 0);
            while bits != 0 {
                let site = cursor + u64::from(bits.trailing_zeros()) * 4;
                assert_eq!(site, expected[next]);
                next += 1;
                bits &= bits - 1;
            }
            cursor += 31 * 4;
        }
    }
    assert_eq!(next, 3);
    kani::cover!(b - a == 120 && c - a == 124 && words.len() == 2, "slots 30 and 31");
    kani::cover!(b - a == 124 && c - a == 128 && words[2] == 3, "slot 32 in the next window");
    kani::cover!(b - a == 128 && words[1] == u64::from(b), "gap forces a new base");
}

// Exclude allocator growth in the nested bitmap loops. Start with an
// empty vector, and prove no push needs a fourth slot.
#[allow(dead_code, reason = "called through kani::stub")]
fn empty<T>() -> Vec<T> {
    Vec::with_capacity(3)
}

#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(words: &mut Vec<T, A>, word: T) {
    assert!(words.push_within_capacity(word).is_ok());
}

// The standard library sort's postcondition is checked by already_sorted.
// Every multiset of even u64 sites has one representative in this order.
#[kani::proof]
#[kani::stub(<[u64]>::sort_unstable, already_sorted)]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::unwind(4)]
fn authenticated_loader_recovers_unique_sites() {
    let [a, b, c]: [u64; 3] = kani::any();
    kani::assume(a <= b && b <= c && (a | b | c) & 1 == 0);
    let words = bald_elf_relr::encode_auth(&mut [a, b, c]);
    assert!(words[0] == a);
    // A literal resets the loader's base. Bitmap position n >= 1
    // adds n*8 to that base. Advance a full 63 slots afterwards.
    let one_site = |word: u64, base: u128| {
        if word & 1 == 0 {
            return u128::from(word);
        }
        let bits = word - 1;
        assert!(bits != 0 && bits & (bits - 1) == 0);
        base + u128::from(bits.trailing_zeros()) * 8
    };
    match words.as_slice() {
        [_] => {
            assert!(a == c);
        }
        [_, word] if a < b && b < c => {
            assert!(word & 1 == 1 && *word > 1);
            let bits = *word - 1;
            let next = u128::from(a) + u128::from(bits.trailing_zeros()) * 8;
            assert!(next == u128::from(b));
            assert!(one_site(1 | (bits & (bits - 1)), u128::from(a)) == u128::from(c));
        }
        [_, word] => {
            assert!(a < c && one_site(*word, u128::from(a)) == u128::from(c));
        }
        [_, second, third] => {
            assert!(a < b && b < c && one_site(*second, u128::from(a)) == u128::from(b));
            let base = if second & 1 == 0 { u128::from(*second) } else { u128::from(a) + 504 };
            assert!(one_site(*third, base) == u128::from(c));
        }
        _ => panic!("at most three words"),
    }
    kani::cover!(a == c && a == u64::MAX - 1, "duplicate at address limit");
    kani::cover!(
        words.len() == 3 && words[1] & 1 == 1 && words[2] & 1 == 0 && c % 8 != b % 8,
        "new residue after a bitmap"
    );
    kani::cover!(words.len() == 2 && a < b && b < c, "two sites in a bitmap");
}
