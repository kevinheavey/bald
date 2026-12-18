use super::{Global, PrefetchStage};
use bald_input_types::SymbolValue;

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

// Track fresh writes per slot and check coverage before conversion, even
// when a later error discards the vector.
struct Slot<T>(Option<T>);
struct UninitVec<T>([Slot<T>; 4]);

impl<T> UninitVec<T> {
    fn new(len: usize) -> Self {
        assert!(len == 4);
        Self(std::array::from_fn(|_| Slot(None)))
    }
    fn slots_mut(&mut self) -> &mut [Slot<T>] {
        &mut self.0
    }
    unsafe fn assume_init(self) -> Vec<T> {
        self.0.map(|slot| slot.0.expect("every slot was written")).into()
    }
}
impl<T> Slot<T> {
    fn write(&mut self, value: T) {
        assert!(self.0.is_none());
        self.0 = Some(value);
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
