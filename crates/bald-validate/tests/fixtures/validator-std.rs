#![forbid(unsafe_code)]

use std::panic;
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Probe;

impl Drop for Probe {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

#[inline(never)]
fn validator_probe(value: u32) -> u32 {
    let _guard = Probe;
    assert_ne!(value, 0, "intentional panic");
    value + 1
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("--version") => println!("validator-std {}", validator_probe(41)),
        Some("--panic") => {
            panic::set_hook(Box::new(|_| {}));
            assert!(panic::catch_unwind(|| validator_probe(0)).is_err());
            println!("caught panic");
        }
        _ => std::process::exit(2),
    }
    assert_eq!(DROPS.load(Ordering::SeqCst), 1);
}
