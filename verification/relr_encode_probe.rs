// Compiled with the original or mutated encoder crate.
const _: () = assert!(usize::BITS == 64);

fn main() {
    let mut args = std::env::args().skip(1);
    let word = match args.next().as_deref() {
        Some("4") => WordSize::Four,
        Some("8") => WordSize::Eight,
        _ => panic!("expected a word size"),
    };
    let mut xs: Vec<u64> = args.map(|s| s.parse().unwrap()).collect();
    std::panic::set_hook(Box::new(|_| {}));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| encode(&mut xs, word)));
    match result {
        Ok(words) => println!("{xs:?} {words:?}"),
        Err(_) => println!("{xs:?} -"),
    }
}
