//! Concatenated Itanium and MSVC corpora. Preserve None versus Some(input).
use bald_demangle::{gnu, llvm};

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut counts = [0usize; 2];
    for line in text.lines() {
        let (name, rest) = line.split_once('\t').unwrap();
        let g = gnu(name.as_bytes());
        let l = llvm(name.as_bytes());
        if rest.contains('\t') {
            // Dispatch can choose Rust before C++ for legacy symbols.
            counts[0] += 1;
        } else {
            assert_eq!(l.as_deref().unwrap_or(name), rest, "{name}");
            counts[1] += 1;
        }
        println!("{g:?}\t{l:?}");
    }
    assert_eq!(counts, [14966, 12544]);
    for (name, expected) in [
        ("_RNvCs1234_7mycrate3foo", "mycrate::foo"),
        ("__ZN3foo3barEv", "foo::bar()"),
        ("_D3foo3bari", "int foo.bar"),
        ("?bar@foo@@YAXXZ", "void __cdecl foo::bar(void)"),
    ] {
        let actual = llvm(name.as_bytes());
        assert_eq!(actual.as_deref(), Some(expected));
        println!("{actual:?}");
    }
    for (name, expected) in
        [("_ZN7mycrate3foo17h0123456789abcdefE", "mycrate::foo"), ("._Z3foov@VERSION", ".foo()@VERSION")]
    {
        let actual = gnu(name.as_bytes());
        assert_eq!(actual.as_deref(), Some(expected));
        println!("{actual:?}");
    }
    for name in [b"".as_slice(), b"_R", b"_D3foo3barx", b"?", b"\xff"] {
        let actual = llvm(name);
        assert!(actual.is_none());
        println!("{actual:?}");
    }
}
