//! One tab-separated symbol, GNU spelling and LLVM spelling per input line.
use bald_itanium_demangle::{demangle, demangle_llvm};

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut count = 0usize;
    for row in text.lines() {
        let (name, expected) = row.split_once('\t').unwrap();
        let (gnu, llvm) = expected.split_once('\t').unwrap();
        let a = demangle(name.as_bytes());
        let b = demangle_llvm(name.as_bytes());
        assert_eq!(a.as_deref().unwrap_or(name), gnu);
        assert_eq!(b.as_deref().unwrap_or(name), llvm);
        println!("{:?}\t{:?}", a, b);
        count += 1;
    }
    assert!(count != 0);
    for depth in [120usize, 127, 128, 250, 500, 10000] {
        let name = format!("_ZN1BI{}i{}E1gEv", "1AI".repeat(depth), "E".repeat(depth));
        let a = demangle(name.as_bytes());
        let b = demangle_llvm(name.as_bytes());
        if depth == 10000 {
            assert!(a.is_none());
        } else {
            let expected = format!("B<{}int>{}::g()", "A<".repeat(depth), " >".repeat(depth));
            assert_eq!(a.as_deref(), Some(expected.as_str()));
            assert!(b.is_some());
        }
        println!("{depth} {:?} {:?}", a, b);
    }
}
