use std::cell::Cell;
use std::panic;

thread_local! { static COUNT: Cell<i32> = const { Cell::new(39) }; }

struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        COUNT.set(COUNT.get().wrapping_add(3));
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn guarded(panic: i32) -> i32 {
    let result = panic::catch_unwind(|| {
        let _g = Guard;
        if panic != 0 {
            panic::resume_unwind(Box::new(42u32));
        }
    });
    match result {
        Ok(()) if panic == 0 => COUNT.get(),
        Err(e) if e.downcast_ref::<u32>() == Some(&42) => COUNT.get(),
        _ => 0,
    }
}
