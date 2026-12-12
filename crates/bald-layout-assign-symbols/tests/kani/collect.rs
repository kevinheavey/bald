use super::{Global, PrefetchStage};
use bald_input_types::SymbolValue;
use std::cell::Cell;

const MINIMUM_RECORD_RUN: usize = 2;
type Result<T> = std::result::Result<T, ()>;

fn prefetch_ahead() -> bool {
    false
}

mod bald_par {
    pub(crate) struct Par;
    impl Par {
        pub fn chunks_mut<'a, T>(&self, values: &'a mut [T], run: usize) -> std::slice::ChunksMut<'a, T> {
            values.chunks_mut(run)
        }
    }
    pub struct Mutex<T>(std::cell::RefCell<T>);
    impl<T> Mutex<T> {
        pub fn new(t: T) -> Self {
            Self(std::cell::RefCell::new(t))
        }
        pub fn with(&self, f: impl FnOnce(&mut T)) {
            f(&mut self.0.borrow_mut());
        }
        pub fn into_inner(self) -> T {
            self.0.into_inner()
        }
    }
}

// Instrument the real writer before it consumes a value. Check coverage
// at conversion, even when a later error discards the vector.
struct UninitVec<T>(bald_parallel_write::UninitVec<T>, Cell<u8>);
struct Writer<'a, T>(bald_parallel_write::SharedInit<'a, T>, &'a Cell<u8>);

impl<T> UninitVec<T> {
    fn new(len: usize) -> Self {
        assert!(len == 4);
        Self(bald_parallel_write::UninitVec::new(len), Cell::new(0))
    }
    fn writer(&mut self) -> Writer<'_, T> {
        Writer(self.0.writer(), &self.1)
    }
    unsafe fn assume_init(self) -> Vec<T> {
        assert!(self.1.get() == 15);
        // SAFETY: every bit witnesses a write and the writer borrow is over.
        unsafe { self.0.assume_init() }
    }
}
impl<T> Writer<'_, T> {
    unsafe fn write(&self, i: usize, value: T) {
        assert!(i < 4 && self.1.get() & (1 << i) == 0);
        self.1.set(self.1.get() | (1 << i));
        // SAFETY: checked fresh and in range.
        unsafe { self.0.write(i, value) }
    }
}
include!("../../src/collect.rs");

#[kani::proof]
#[kani::unwind(6)]
fn collecting_two_chunks_initializes_even_on_error() {
    let mut globals = [(); 4].map(|_| Global::undefined(b"g"));
    let mut values = [SymbolValue::ZERO; 4];
    let swept = u64::from(kani::any::<u8>() & 15);
    let present = kani::any::<[bool; 4]>();
    let failed = kani::any::<[bool; 4]>();
    let output = collect_global_records(
        &bald_par::Par,
        (&mut globals, &mut values),
        &[swept],
        2,
        |i, (_, value)| {
            *value = SymbolValue::resolved(i as u64 + 1);
            if failed[i] { Err(()) } else { Ok(present[i].then_some(i)) }
        },
        |_, _| {},
    );
    let mut reject = false;
    for i in 0..4 {
        let active = swept & (1 << i) == 0;
        reject |= active && failed[i];
        assert!(values[i].resolved_value() == if active { i as u64 + 1 } else { 0 });
        if let Ok(ref rows) = output {
            assert!(rows.len() == 4);
            assert!(rows[i] == (active && present[i]).then_some(i));
        }
    }
    assert!(output.is_err() == reject);
    kani::cover!(swept == 3 && reject && failed[3], "discarded chunk followed by an error");
    kani::cover!(swept == 5 && !reject && present[3] && !present[1], "success with optional and discarded records");
}
