use std::cell::Cell;
thread_local! { static CALLS: Cell<i32> = const { Cell::new(0) }; }
#[unsafe(no_mangle)] pub extern "C" fn rust_sum(n: i32) -> i32 { CALLS.set(CALLS.get() + 1); (1..=n).collect::<Vec<_>>().iter().sum::<i32>() + CALLS.get() }
#[unsafe(no_mangle)] pub extern "C" fn rust_catch() -> i32 {
    std::panic::set_hook(Box::new(|_| {}));
    std::panic::catch_unwind(|| panic!("inside")).is_err() as i32
}
