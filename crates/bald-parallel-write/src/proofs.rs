use std::mem::MaybeUninit;

// Each token encodes its part and position. Seed spare storage with a
// distinct sentinel so a missing write is observable before publication.
#[kani::proof]
#[kani::unwind(5)]
fn three_parts_move_each_token_to_its_serial_position() {
    let lengths = kani::any::<[u8; 3]>().map(|n| usize::from(n & 3));
    let [a, b, c] = lengths;
    let total = a + b + c;
    let mut output = [MaybeUninit::new(0u8); 9];
    let slots = super::split_parts(&mut output[..total], lengths.into_iter());
    assert_eq!(slots.len(), 3);
    for (i, slot) in slots.into_iter().enumerate() {
        assert_eq!(slot.len(), lengths[i]);
        let tokens = (0..lengths[i]).map(|j| (1 + i * 3 + j) as u8);
        super::move_part(slot, tokens);
    }
    let probe = kani::any_where(|i: &usize| *i < 9);
    let expected = if probe < a {
        1 + probe
    } else if probe < a + b {
        4 + (probe - a)
    } else if probe < total {
        7 + (probe - a - b)
    } else {
        0
    };
    // SAFETY: every byte was initialized to the sentinel first.
    assert_eq!(unsafe { output[probe].assume_init() } as usize, expected);
    kani::cover!(total == 0, "no values");
    kani::cover!(total == 9, "all full");
    kani::cover!(b == 0 && total == 6, "empty middle");
}

#[kani::proof]
#[kani::unwind(5)]
fn marked_ordinals_publish_in_serial_order() {
    let [a, b, c]: [u8; 3] = kani::any();
    kani::assume(a < 128 && b < 128 && c < 128);
    let total = kani::any_where(|n: &usize| (65..=128).contains(n));
    use std::sync::atomic::AtomicU64;
    let bits = [const { AtomicU64::new(0) }; 2];
    let left = [(a as usize, 1u8), (b as usize, 2)];
    let right = [(c as usize, 3)];
    super::mark_ordinals(&bits, &left);
    super::mark_ordinals(&bits, &right);
    let words = bits.map(AtomicU64::into_inner);
    let population = (words[0].count_ones() + words[1].count_ones()) as usize;
    let (starts, count) = super::ordinal_starts::<4096>(&words, &[population]);
    let accepted = super::validate_ordinals(&words, count, 3, total).is_ok();
    let distinct = a != b && a != c && b != c;
    assert_eq!(accepted, distinct && usize::from(a.max(b).max(c)) < total);
    kani::cover!(!accepted && a == c, "duplicate across shards");
    kani::cover!(!accepted && distinct && c == 127, "padding bit");
    if accepted {
        assert_eq!(count, 3);
        let mut output = [MaybeUninit::new(0); 3];
        let slots = super::SharedInit::new(&mut output);
        let mut seen = [false; 3];
        let mut store = |rank: usize, value| {
            assert!(!seen[rank]);
            seen[rank] = true;
            // SAFETY: the check above proves that this slot is fresh and in bounds.
            unsafe { slots.write(rank, value) };
        };
        if kani::any() {
            super::emit_ordinals(&words, &starts, left, &mut store);
            super::emit_ordinals(&words, &starts, right, &mut store);
        } else {
            super::emit_ordinals(&words, &starts, right, &mut store);
            super::emit_ordinals(&words, &starts, left, &mut store);
        }
        assert!(seen[0] && seen[1] && seen[2]);
        // SAFETY: all three stores were observed.
        let output = unsafe { super::assume_init_prefix(&output, count) };
        assert_eq!(output[usize::from(b < a) + usize::from(c < a)], 1);
        assert_eq!(output[usize::from(a < b) + usize::from(c < b)], 2);
        assert_eq!(output[usize::from(a < c) + usize::from(b < c)], 3);
        kani::cover!(a == 64 && b == 63 && c == 0, "three descending across boundary");
    }
}
