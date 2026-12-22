//! A `cdylib` or `staticlib` without a system: the host calls its exports.
use std::collections::BTreeMap;

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    fn log(text: *const u8, length: usize);
}

fn say(text: &str) {
    unsafe { log(text.as_ptr(), text.len()) }
}

#[unsafe(no_mangle)]
pub extern "C" fn describe(n: u32) -> u64 {
    let mut squares = BTreeMap::new();
    for i in 0..n {
        squares.insert(i, u64::from(i).pow(2));
    }
    say(&format!("{squares:?}"));
    squares.values().sum()
}

#[unsafe(no_mangle)]
pub static ANSWER: [u32; 3] = [4, 5, 6];

#[unsafe(no_mangle)]
pub extern "C" fn fail(index: usize) -> u32 {
    ANSWER[index]
}
