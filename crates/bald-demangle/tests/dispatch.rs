use bald_demangle::{gnu, llvm};
#[test]
fn frontend_dispatch_preserves_languages_and_prefixes() {
    for (name, expected) in [
        ("_RNvCs1234_7mycrate3foo", "mycrate::foo"),
        ("__ZN3foo3barEv", "foo::bar()"),
        ("._Z3foov", ".foo()"),
        ("__Z3foov", "foo()"),
        ("___Z3foov_block_invoke", "invocation function for block in foo()"),
        ("____Z3foov_block_invoke_12.cold", "invocation function for block in foo()"),
        ("__alloc_token_12__Znwm", "operator new(unsigned long) (.alloc_token)"),
        ("__alloc_token__Znwm", "operator new(unsigned long) (.alloc_token)"),
        ("_Dmain", "D main"),
        ("_D3foo3bari", "int foo.bar"),
        ("_D3foo6__vtblZ", "vtable for foo"),
        ("?bar@foo@@YAXXZ", "void __cdecl foo::bar(void)"),
    ] {
        assert_eq!(llvm(name.as_bytes()).as_deref(), Some(expected), "{name}");
    }
    for name in ["f", "St", "____Z3foov", "___Z3foov_block_invoke_", "__alloc_token_x__Znwm", "_D3foo3barx"] {
        assert_eq!(llvm(name.as_bytes()), None, "{name}");
    }
    for (name, expected) in [
        ("_ZN7mycrate3foo17h0123456789abcdefE", "mycrate::foo"),
        ("_RNvCs1234_7mycrate3bar", "mycrate::bar"),
        ("._Z3foov", ".foo()"),
        ("$_Z3barv", "$bar()"),
        ("..$._Z3foov", "..$.foo()"),
    ] {
        assert_eq!(gnu(name.as_bytes()).as_deref(), Some(expected), "{name}");
    }
    assert_eq!(llvm(b"_ZN7mycrate3foo17h0123456789abcdefE").as_deref(), Some("mycrate::foo::h0123456789abcdef"));
}

#[test]
fn d_back_references_are_bounded() {
    // Each `Q` repeats the long name at the start.
    let repeated = |long: usize, times: usize| {
        let mut name = format!("_D{long}{}", "a".repeat(long));
        for _ in 0..times {
            let (mut back, mut reference) = (name.len() - "_D".len(), Vec::new());
            while back != 0 {
                reference.push(b'A' + (back % 26) as u8);
                back /= 26;
            }
            reference[0] = reference[0].to_ascii_lowercase();
            name.push('Q');
            name.extend(reference.iter().rev().map(|&digit| char::from(digit)));
        }
        name + "Z"
    };
    let once = "a".repeat(1000);
    assert_eq!(llvm(repeated(1000, 2).as_bytes()), Some(format!("{once}.{once}.{once}")));
    assert_eq!(llvm(repeated(50_000, 10_000).as_bytes()), None);
    // A chain of references to one type, and one that leads nowhere.
    let chain = |links: usize, ty: &str| {
        let name = format!("x{ty}Qb{}", "Qc".repeat(links));
        format!("_D{}{name}Qc", name.len())
    };
    assert!(llvm(chain(3, "i").as_bytes()).unwrap().starts_with("int xiQbQcQcQc"));
    assert!(llvm(chain(400_000, "i").as_bytes()).unwrap().starts_with("int xiQbQc"));
    assert_eq!(llvm(chain(400_000, "y").as_bytes()), None);
    // Each word goes in front of the ones before it.
    assert_eq!(llvm(b"_D9x6__initZ9x6__vtblZQsQkZ").as_deref(), Some("vtable for initializer for x6__initZ.x6__vtblZ"));
}

#[test]
fn broken_rust_names_are_left_at_their_first_error() {
    // Each tuple refers back into itself. Printed up to rustc-demangle's
    // limit of 1 MB, one name takes some 5 ms.
    let started = std::time::Instant::now();
    for crate_name in 1000..3000 {
        let name = format!("_RINvC1a5b{crate_name}TTTTTTTTTTlBh_EBg_EBf_EBe_EBd_EBc_EBb_EBa_EB9_EB8_EE");
        assert_eq!(bald_demangle::gnu(name.as_bytes()), None);
        assert_eq!(bald_demangle::llvm(name.as_bytes()), None);
    }
    assert!(started.elapsed() < std::time::Duration::from_secs(5));
}
