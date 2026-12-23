//! Weak externals that lld-link accepts are no duplicate definitions:
//! defaults that name the same global, one of them weak itself, and weak
//! definitions beside a strong one that /OPT:REF later collects, and
//! differing absolute definitions beside such a regular one.

use bald_test_support_pe::pe::{P, bald_msvc, lld_link, run};

#[test]
fn weak_defaults_naming_one_global_or_beside_a_collected_strong_definition_link() {
    let Some(p) = P::with_tools() else { return };
    let triple = "x86_64-windows-msvc";
    let chain = [
        p.assemble("main", triple, ".text\n.globl start\nstart: call user_a\ncall user_b\nret\n.globl bar\nbar: ret\n"),
        p.assemble("a", triple, ".weak bar\n.weak foo\nfoo = bar\n.text\n.globl user_a\nuser_a: jmp foo\n"),
        p.assemble("b", triple, ".weak foo\nfoo = bar\n.text\n.globl user_b\nuser_b: jmp foo\n"),
    ];
    let c = |name: &str, source: &str| p.cc_flags(triple, name, source, &[]);
    let collected = [
        c("m.c", "int get1(void), get3(void);\nint start(void) { return get1() + get3(); }\n"),
        c("w1.c", "int get1(void) { return 1; }\n__attribute__((weak)) int hook(void) { return 10; }\n"),
        p.cc_flags(
            triple,
            "s.cpp",
            "extern \"C\" inline int hook(void) { return 20; }\ntemplate <int> int touch() { return hook(); }\n\
             template int touch<0>();\n",
            &["-xc++", "-O0"],
        ),
        c("w3.c", "int get3(void) { return 3; }\n__attribute__((weak)) int hook(void) { return 30; }\n"),
    ];
    for (inputs, opt) in [(&chain[..], "/opt:ref"), (&collected[..], "/opt:ref"), (&collected[..], "/opt:noref")] {
        run(lld_link("start", &p.path("lld.exe")).arg(opt).args(inputs));
        run(bald_msvc("start", &p.path("bald.exe")).arg(opt).args(inputs).env("BALD_CACHE", "0"));
    }
}

#[test]
fn differing_absolutes_beside_a_collected_regular_definition_link() {
    let Some(p) = P::with_tools() else { return };
    let triple = "x86_64-windows-msvc";
    let inputs = [
        p.assemble("main", triple, ".text\n.globl start\nstart: ret\n"),
        p.assemble("com", triple, ".section .text,\"xr\",discard,foo\n.globl foo\nfoo: ret\n"),
        p.assemble("abs1", triple, ".globl foo\nfoo = 0x55\n"),
        p.assemble("abs2", triple, ".globl foo\nfoo = 0x56\n"),
    ];
    for opt in ["/opt:ref", "/opt:noref"] {
        run(lld_link("start", &p.path("lld.exe")).arg(opt).args(&inputs));
        run(bald_msvc("start", &p.path("bald.exe")).arg(opt).args(&inputs).env("BALD_CACHE", "0"));
    }
    // Between the absolutes it settles the name in time as well.
    let between = [&inputs[0], &inputs[2], &inputs[1], &inputs[3]];
    run(lld_link("start", &p.path("lld.exe")).args(between));
    run(bald_msvc("start", &p.path("bald.exe")).args(between).env("BALD_CACHE", "0"));
    // Without the regular definition, or before it, the absolutes conflict.
    for conflicting in [&[0, 2, 3][..], &[0, 2, 3, 1]] {
        let objects: Vec<_> = conflicting.iter().map(|&i| &inputs[i]).collect();
        assert!(!lld_link("start", &p.path("lld.exe")).args(&objects).output().unwrap().status.success());
        let output = bald_msvc("start", &p.path("bald.exe")).args(&objects).env("BALD_CACHE", "0").output().unwrap();
        assert!(String::from_utf8_lossy(&output.stderr).contains("conflicting absolute symbol foo"));
    }
}
