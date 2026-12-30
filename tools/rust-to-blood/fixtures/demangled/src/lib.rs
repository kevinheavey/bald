//! `rustc_demangle`: its names, and how it shows broken and long ones. And `crc32fast`.
use rustc_demangle::try_demangle;

pub fn shown(name: &str) -> Option<String> {
    Some(format!("{:#}", try_demangle(name).ok()?))
}

#[test]
fn legacy() {
    for (name, text) in [
        ("_ZN4testE", "test"),
        ("ZN4test1a2bcE", "test::a::bc"),
        ("__ZN3foo17h05af221e174051e9E", "foo"),
        ("_ZN3foo17h05af221e174051e9E.llvm.9D1C9369", "foo"),
        ("_ZN3foo17h05af221e174051e9E.exit.i", "foo.exit.i"),
        ("_ZN3foo17h05af221e174051eg1aE", "foo::h05af221e174051eg::a"),
        ("_ZN35Bar$LT$$u5b$u32$u3b$$u20$4$u5d$$GT$E", "Bar<[u32; 4]>"),
        ("_ZN28_$u7b$$u7b$closure$u7d$$u7d$E", "{{closure}}"),
        ("_ZN13core..fmt.a$bE", "core::fmt.a$b"),
        ("_ZN9a$u1b$b.cE", "a$u1b$b.c"),
        ("_ZN8a$uE9$.bE", "a$uE9$.b"),
        ("_ZN7$u2603$E", "☃"),
        ("_ZNE", ""),
    ] {
        assert_eq!(shown(name).as_deref(), Some(text), "{name}");
    }
    for name in ["test", "_ZN4test", "_ZN04tesE", "_ZN3fooE.llvm moocow", "_ZN3fooEx", "_ZN3féE", "_ZN99999999999999999999aE", "", "_ZN"] {
        assert_eq!(shown(name), None, "{name}");
    }
}

#[test]
fn v0() {
    for (name, text) in [
        ("_RNvC6_123foo3bar", "123foo::bar"),
        ("_RNqCs4fqI2P2rA04_11utf8_identsu30____7hkackfecea1cbdathfdh9hlq6y", "utf8_idents::საჭმელად_გემრიელი_სადილი"),
        ("_RNCNCNgCs6DXkGYLi8lr_2cc5spawn00B5_", "cc::spawn::{closure#0}::{closure#0}"),
        ("_RINbNbCskIICzLVDPPb_5alloc5alloc8box_freeDINbNiB4_5boxed5FnBoxuEp6OutputuEL_ECs1iopQbuBiw2_3std", "alloc::alloc::box_free::<dyn alloc::boxed::FnBox<(), Output = ()>>"),
        ("_RNvMC0INtC8arrayvec8ArrayVechKj7b_E3new", "<arrayvec::ArrayVec<u8, 123>>::new"),
        ("_RMC0INtC8arrayvec8ArrayVechKjffffffffffffffff_E", "<arrayvec::ArrayVec<u8, 18446744073709551615>>"),
        ("_RMC0INtC8arrayvec8ArrayVechKo1ffffffffffffffff_E", "<arrayvec::ArrayVec<u8, 0x1ffffffffffffffff>>"),
        ("_RINtNtC1f4main1aKRe616263_E", "f::main::a::<\"abc\">"),
        ("_RIC0Kc27_E", "::<'\\''>"),
        ("_RIC0KRe27220a_E", "::<\"'\\\"\\n\">"),
        ("_RIC0KVNtC4core6OptionTb1_a_EE", "::<{core::Option(true, 0)}>"),
        ("_RIC0KTRAh1_h2_Eb0_EE", "::<{(&[1, 2], false)}>"),
        ("_RIC0FG_KCRL0_hEuE", "::<for<'a> extern \"C\" fn(&'a u8)>"),
        ("_RIC0FUK5sys_yEhE", "::<unsafe extern \"sys-y\" fn() -> u8>"),
        ("_RIC0ThEThhEQL_hPhOhAhj3_ShE", "::<(u8,), (u8, u8), &mut u8, *const u8, *mut u8, [u8; 3], [u8]>"),
        ("_RNvC1a1b.llvm.12", "a::b"),
        ("_RNvC1a1b.cold", "a::b.cold"),
        ("_RIC0DG_C1tEL0_E", "::<dyn for<'a> t + '{invalid syntax}>"),
    ] {
        assert_eq!(shown(name).unwrap_or_default(), text, "{name}");
    }
    for name in ["_R", "_RNv", "_Ra", "_RNvC1a1bé", "_RNvC1a1b cold"] {
        assert_eq!(shown(name), None, "{name}");
    }
}

/// A name that is too deep, and one that would print more than a million bytes.
#[test]
fn limits() {
    let mut deep = "_RMC0".to_owned();
    for _ in 0..600 {
        deep.push('R');
    }
    deep.push('h');
    assert_eq!(shown(&deep), None);
    // Each tuple holds the last one twice.
    let mut long = "_RMC0T".to_owned();
    let mut last = "h".to_owned();
    for _ in 0..30 {
        let at = long.len() - 2;
        long.push_str(&format!("T{last}{last}E"));
        last = format!("B{}_", digits(at));
    }
    long.push('E');
    let text = shown(&long).unwrap();
    assert!(text.ends_with("{size limit reached}"));
    assert!(text.len() > 1_000_000 && text.len() <= 1_000_020);
}

/// A number as a name says it: one less, in base 62.
fn digits(n: usize) -> String {
    if n == 0 {
        return String::new();
    }
    let mut n = n - 1;
    let mut out = Vec::new();
    loop {
        out.push(b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"[n % 62]);
        n /= 62;
        if n == 0 {
            break;
        }
    }
    out.reverse();
    String::from_utf8(out).unwrap()
}

#[test]
fn checksums() {
    assert_eq!(crc32fast::hash(b"123456789"), 0xCBF4_3926);
    let mut whole = crc32fast::Hasher::new();
    whole.update(b"1234");
    whole.update(b"");
    whole.update(b"56789");
    assert_eq!(whole.finalize(), 0xCBF4_3926);
    let mut other = crc32fast::Hasher::new_with_initial(u32::MAX);
    other.update(b"123456789");
    assert_eq!(!other.finalize(), 0x2DFD_2D88);
}

#[test]
fn as_bytes() {
    let or_else = |name| shown(name).map_or_else(|| b"none".to_vec(), String::into_bytes);
    assert_eq!(or_else("_ZN1a1bE"), b"a::b");
    assert_eq!(or_else("a"), b"none");
}
