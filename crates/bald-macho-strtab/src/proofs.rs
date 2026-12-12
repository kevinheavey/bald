// Three contiguous entries as supplied by deferred interning.
pub(super) struct Pending<'a> {
    strings: [(u32, &'a [u8]); 3],
    committed: usize,
    end: usize,
}
use std::cell::Cell;

// Compile the actual publication path against a checked buffer. The
// existing prefix is inaccessible through spare_capacity_mut, unfilled
// slots are None, and a second store to the same slot is an error.
pub(super) struct Vec<T> {
    entries: [Cell<Option<T>>; 11],
    len: usize,
    probe: usize,
}

impl Vec<u8> {
    fn reserve(&mut self, added: usize) {
        assert!(self.len + added <= self.entries.len());
    }

    fn len(&self) -> usize {
        self.len
    }

    fn spare_capacity_mut(&mut self) -> &mut [Cell<Option<u8>>] {
        &mut self.entries[self.len..]
    }

    unsafe fn set_len(&mut self, len: usize) {
        if (self.len..len).contains(&self.probe) {
            assert!(self.entries[self.probe].get().is_some());
        }
        self.len = len;
    }
}

mod bald_parallel_write {
    use std::cell::Cell;
    use std::mem::MaybeUninit;

    pub struct SharedMut<'a>(&'a [Cell<Option<u8>>]);
    impl<'a> SharedMut<'a> {
        pub fn new(output: &'a mut [Cell<Option<u8>>]) -> Self {
            Self(output)
        }

        pub unsafe fn copy_from_nonoverlapping(&self, at: usize, src: *const MaybeUninit<u8>, len: usize) {
            for i in 0..len {
                // SAFETY: the production caller passes a live byte slice.
                unsafe { self.write(at + i, src.add(i).read()) };
            }
        }

        pub unsafe fn write(&self, i: usize, byte: MaybeUninit<u8>) {
            // SAFETY: either a source byte or the terminating NUL.
            let byte = unsafe { byte.assume_init() };
            assert!(self.0[i].replace(Some(byte)).is_none());
        }
    }
}

mod bald_par {
    pub struct Par(pub [usize; 3]);
    pub struct Tasks<'a, T>(pub &'a [T], pub [usize; 3]);

    impl Par {
        pub fn chunks<'a, T>(&self, inputs: &'a [T], size: usize) -> Tasks<'a, T> {
            assert!(size == 1 && inputs.len() == 3);
            Tasks(inputs, self.0)
        }
    }
}

mod rayon {
    pub mod prelude {
        use super::super::bald_par::Tasks;

        pub trait Dispatch<T> {
            fn for_each(self, f: impl Fn(&[T]));
        }

        impl<T> Dispatch<T> for Tasks<'_, T> {
            fn for_each(self, f: impl Fn(&[T])) {
                for index in self.1 {
                    f(&self.0[index..][..1]);
                }
            }
        }
    }
}

include!("commit.rs");

// Deferred interning supplies a contiguous sequence of offset/name pairs.
// Check all six worker schedules, including empty strings, with a separate
// serial append independent of the offsets used by the writers.
#[kani::proof]
#[kani::unwind(4)]
fn pending_slots_are_published_once_in_append_order() {
    let first = kani::any_where(|i: &usize| *i < 3);
    let second = kani::any_where(|i: &usize| *i < 3 && *i != first);
    let par = bald_par::Par([first, second, 3 - first - second]);
    let prefix: [u8; 2] = kani::any();
    let inputs: [[u8; 2]; 3] = kani::any();
    let lengths = kani::any::<[u8; 3]>().map(|n| usize::from(n % 3));
    let probe = kani::any_where(|i: &usize| *i < 11);
    let mut table = Vec { entries: [const { Cell::new(None) }; 11], len: 2, probe };
    table.entries[0].set(Some(prefix[0]));
    table.entries[1].set(Some(prefix[1]));
    let start = [2, 3 + lengths[0], 4 + lengths[0] + lengths[1]];
    let strings = [0usize, 1, 2].map(|i| (start[i] as u32, &inputs[i][..lengths[i]]));
    let pending = Pending { strings, committed: 2, end: start[2] + lengths[2] + 1 };
    commit_pending(&par, &mut table, pending);

    let mut expected = prefix.get(probe).copied();
    let mut next = prefix.len();
    for i in 0..3 {
        for j in 0..lengths[i] {
            if probe == next {
                expected = Some(inputs[i][j]);
            }
            next += 1;
        }
        if probe == next {
            expected = Some(0);
        }
        next += 1;
    }
    assert!(table.len == next);
    assert!(table.entries[probe].get() == expected);
    kani::cover!(first == 2 && second == 1 && next == 11, "reverse order with full names");
    kani::cover!(first == 1 && lengths[1] == 0 && lengths[0] == 2, "empty middle worker writes its NUL");
}
