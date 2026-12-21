use std::panic::{catch_unwind, panic_any, set_hook};

type Callback = extern "C-unwind" fn(i32) -> i32;
type Step = extern "C-unwind" fn(Callback, i32) -> i32;

extern "C-unwind" fn fail(n: i32) -> i32 {
    panic_any(n)
}

#[unsafe(no_mangle)]
pub extern "C" fn catch_rust(step: Step) -> i32 {
    set_hook(Box::new(|_| {}));
    match catch_unwind(|| step(fail, 40)) {
        Err(e) => *e.downcast_ref::<i32>().unwrap(),
        Ok(_) => -1,
    }
}
