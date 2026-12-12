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

mod append {
    const PARALLEL_APPEND: usize = 1;
    mod bald_par {
        pub(crate) struct Par(pub bool);

        impl Par {
            pub(super) fn into_iter<T>(&self, pieces: super::Vec<T>) -> impl Iterator<Item = T> {
                match pieces {
                    super::Vec::Two([a, b]) if self.0 => super::Vec::Two([b, a]).into_iter(),
                    other => other.into_iter(),
                }
            }

            pub fn install_in(&self, _: &rayon::ThreadPool, write: impl FnOnce(&Self)) {
                write(self);
            }
        }
    }
    // The three input runs contain at most two nonempty entries. Model
    // those rows and their disjoint jobs inline. The output vector,
    // reserve, spare slices and publication remain the real Vec operations.
    enum Vec<T> {
        Empty,
        One([T; 1]),
        Two([T; 2]),
    }
    impl<T> Vec<T> {
        fn new() -> Self {
            Self::Empty
        }
        fn with_capacity(cap: usize) -> Self {
            assert!(cap <= 2);
            Self::new()
        }
        fn push(&mut self, item: T) {
            *self = match ::std::mem::replace(self, Self::Empty) {
                Self::Empty => Self::One([item]),
                Self::One([a]) => Self::Two([a, item]),
                Self::Two(_) => panic!("third nonempty run"),
            };
        }
    }
    impl<T> ::std::ops::Deref for Vec<T> {
        type Target = [T];
        fn deref(&self) -> &[T] {
            match self {
                Self::Empty => &[],
                Self::One(a) => a,
                Self::Two(a) => a,
            }
        }
    }
    impl<T> IntoIterator for Vec<T> {
        type Item = T;
        type IntoIter = std::iter::Chain<std::option::IntoIter<T>, std::option::IntoIter<T>>;
        fn into_iter(self) -> Self::IntoIter {
            let [a, b] = match self {
                Self::Empty => [None, None],
                Self::One([a]) => [Some(a), None],
                Self::Two([a, b]) => [Some(a), Some(b)],
            };
            a.into_iter().chain(b)
        }
    }
    impl<'a, T> IntoIterator for &'a Vec<T> {
        type Item = &'a T;
        type IntoIter = ::std::slice::Iter<'a, T>;
        fn into_iter(self) -> Self::IntoIter {
            self.iter()
        }
    }
    impl<T> FromIterator<T> for Vec<T> {
        fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
            let mut rows = Self::new();
            for item in items {
                rows.push(item);
            }
            rows
        }
    }

    include!("append.rs");

    #[kani::proof]
    #[kani::unwind(4)]
    fn three_runs_extend_only_the_reserved_suffix() {
        let lengths = kani::any::<[u8; 3]>().map(|n| usize::from(n % 3));
        kani::assume(lengths.contains(&0));
        // Distinct nonzero tokens distinguish every legal source from the spare canary.
        let tokens: [[u8; 2]; 3] = [[1, 2], [3, 4], [5, 6]];
        let prefix = kani::any::<u8>();
        let mut output = std::vec::Vec::with_capacity(6);
        output.push(prefix);
        // The proof allocator reserves exactly the requested capacity.
        let [a, b, c, d, e] = output.spare_capacity_mut() else { panic!("expected five spare bytes") };
        a.write(0);
        b.write(0);
        c.write(0);
        d.write(0);
        e.write(0);
        let reverse = kani::any();
        append_runs(&bald_par::Par(reverse), None, &mut output, (0..3).map(|i| &tokens[i][..lengths[i]]));
        // Validate the published extent before indexing any result.
        assert!(output.len() == 1 + lengths[0] + lengths[1] + lengths[2]);
        assert!(output[0] == prefix);
        let mut next = 1;
        for run in 0..3 {
            for i in 0..lengths[run] {
                assert!(output[next] == tokens[run][i]);
                next += 1;
            }
        }
        assert!(output.len() == next);
        assert!(output.capacity() == 6);
        let spare = output.spare_capacity_mut();
        let i = kani::any_where(|i: &usize| *i < spare.len());
        // SAFETY: all spare slots were initialized above and reserve
        // cannot reallocate when the original capacity is sufficient.
        assert!(unsafe { spare[i].assume_init() } == 0);
        kani::cover!(reverse && next == 5 && lengths[1] == 0, "both nonempty runs complete out of order");
        kani::cover!(!reverse && next == 4 && lengths[0] == 0, "unequal runs and empty first");
        kani::cover!(next == 1, "all runs empty");
    }
}
