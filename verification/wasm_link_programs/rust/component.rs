//! A WASI 0.2 program, which rustc's `wasm-component-ld` links and then makes a component of.
use std::collections::BTreeMap;

fn main() {
    let words: BTreeMap<_, _> = std::env::args().skip(1).map(|a| (a.len(), a)).collect();
    println!("{words:?}");
    println!("{:?}", std::env::var("CORPUS"));
    if words.len() > 1 {
        std::process::exit(3);
    }
}
