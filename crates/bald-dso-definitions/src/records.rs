//! A slice of values that lookups and walks fill in as they reach them. Every
//! read of an index gets the one value that the first of them stored there.
//!
//! Proofs about the definitions of a library use a model of [`Records::get`]:
//! it returns what `make` returns. So `make` must be a function of the index.
use bald_input_storage::LinkStorage;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicPtr, AtomicU8, Ordering};

/// Record addresses, with their type erased so [`Records`] stays covariant.
/// They stay pointers: a reference read back from an integer would
/// have no provenance. Each is written once, before its state becomes 2.
struct Addresses(Box<[UnsafeCell<MaybeUninit<AtomicPtr<()>>>]>);
// SAFETY: an address is written by the one thread that moved its state from
// 0 to 1, and read only after the state is 2 (release/acquire).
unsafe impl Sync for Addresses {}

pub(crate) struct Records<'link, T> {
    first: NonNull<T>,
    /// Fill state per record: 0 empty, 1 being written, 2 ready.
    states: Box<[AtomicU8]>,
    addresses: Addresses,
    values: PhantomData<&'link T>,
}
// SAFETY: each record is written once under its slot's state protocol, by a
// thread that may not be the one that made or drops this.
unsafe impl<T: Send + Sync> Send for Records<'_, T> {}
unsafe impl<T: Send + Sync> Sync for Records<'_, T> {}

impl<'link, T: Copy> Records<'link, T> {
    /// `count` empty slots.
    pub fn new(storage: &'link LinkStorage, count: usize) -> Self {
        let slots: &'link mut [MaybeUninit<T>] = storage.slice_uninit(count);
        Records {
            states: (0..count).map(|_| AtomicU8::new(0)).collect(),
            addresses: Addresses((0..count).map(|_| UnsafeCell::new(MaybeUninit::uninit())).collect()),
            first: NonNull::from(slots).cast(),
            values: PhantomData,
        }
    }

    /// The address of the first slot. The others follow in order.
    pub fn base(&self) -> usize {
        self.first.as_ptr() as usize
    }

    /// Record `index`, which `make` makes if no call has yet.
    ///
    /// # Panics
    ///
    /// If there is no such slot.
    #[inline(always)]
    pub fn get(&self, index: usize, make: impl FnOnce() -> T) -> &&'link T {
        if self.states[index].load(Ordering::Acquire) != 2 {
            self.fill(index, make);
        }
        let address = self.addresses.0[index].get();
        // SAFETY: state 2 means the record and its address are written, and
        // neither changes again; an `AtomicPtr` has the layout of a reference.
        unsafe { &*address.cast::<&'link T>() }
    }

    /// Write record `index`, or wait for the thread that does.
    #[inline(never)]
    fn fill(&self, index: usize, make: impl FnOnce() -> T) {
        let state = &self.states[index];
        if state.compare_exchange(0, 1, Ordering::Acquire, Ordering::Acquire).is_ok() {
            // SAFETY: index < count; this thread alone writes this record
            // and its address.
            unsafe {
                let place = self.first.add(index);
                place.write(make());
                (*self.addresses.0[index].get()).write(AtomicPtr::new(place.as_ptr().cast()));
            }
            state.store(2, Ordering::Release);
        } else {
            while state.load(Ordering::Acquire) != 2 {
                std::hint::spin_loop();
            }
        }
    }
}

#[test]
fn racing_threads_share_the_first_record_of_each_slot() {
    let storage = LinkStorage::new();
    let records: Records<'_, (usize, &[u8])> = Records::new(&storage, 3);
    let made = std::sync::atomic::AtomicUsize::new(0);
    let read = || {
        [2, 0, 2].map(|index| {
            let record = *records.get(index, || {
                made.fetch_add(1, Ordering::Relaxed);
                (index, b"name")
            });
            assert_eq!(*record, (index, b"name".as_slice()));
            std::ptr::from_ref(record) as usize
        })
    };
    let [first, second] = std::thread::scope(|scope| [scope.spawn(read), scope.spawn(read)].map(|t| t.join().unwrap()));
    assert_eq!(first, second);
    let size = std::mem::size_of::<(usize, &[u8])>();
    assert_eq!(first, [2, 0, 2].map(|index| records.base() + index * size));
    // Slot 1 stays empty, and is dropped so.
    assert_eq!(made.into_inner(), 2);
}

/// What the proofs assume of [`Records`]: each slot gives the value of its first closure, and
/// there is a slot for each of `count` and no other.
#[test]
fn each_slot_keeps_its_first_value() {
    for count in [0, 1, 7] {
        let storage = LinkStorage::new();
        let records: Records<'_, usize> = Records::new(&storage, count);
        for index in (0..count).rev() {
            assert_eq!(**records.get(index, || 3 * index), 3 * index);
        }
        for index in 0..count {
            assert_eq!(**records.get(index, || unreachable!("the slot is full")), 3 * index);
        }
        let past = std::panic::AssertUnwindSafe(|| **records.get(count, || 0));
        assert!(std::panic::catch_unwind(past).is_err());
    }
}
