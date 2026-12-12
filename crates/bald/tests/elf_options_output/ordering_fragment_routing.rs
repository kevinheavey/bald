#![cfg(target_os = "linux")]
use bald_test_support_base::{bald_bfd_executable, elf_core::TestDir};
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};

fn assemble(t: &TestDir, name: &str, text: &str) {
    t.write(&format!("{name}.s"), text);
    command_in("clang", t.dir.path())
        .args(["-c", &format!("{name}.s"), "-o", &format!("{name}.o")])
        .checked_as("assemble");
}

#[test]
fn parallel_fragment_routing_keeps_overflow_names_and_captures_orphans() {
    let t = TestDir::new();
    let mut source = String::new();
    for i in 0..8300 {
        source.push_str(&format!(".section filler{i},\"\"\n.byte 0\n"));
    }
    source.push_str(".text\n.globl _start\n_start: ret\n.section fastpath,\"ax\"\n.globl hot\nhot: ret\n.section hotvars,\"aw\"\n.quad 7\n");
    assemble(&t, "parallel", &source);
    t.write("order", ".text : { *(fastpath) }\n.data : { *(hotvars) }\n");
    let ld = t.path("ld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &ld).unwrap();
    uncached_in(ld, t.dir.path())
        .args(["parallel.o", "--section-ordering-file=order", "-o", "out"])
        .checked_as("parallel link");
    let headers = command_in("readelf", t.dir.path()).args(["-SW", "out"]).checked_as("headers");
    let headers = String::from_utf8_lossy(&headers.stdout);
    assert!(!headers.contains(" fastpath ") && !headers.contains(" hotvars "));
    let nm = command_in("nm", t.dir.path()).args(["-n", "out"]).checked_as("symbols");
    assert_eq!(
        String::from_utf8_lossy(&nm.stdout).lines().find(|l| l.contains(" T ")).unwrap().split_whitespace().last(),
        Some("hot")
    );
}

#[test]
fn mergeable_fragment_input_is_routed_before_packing_and_gc_keeps_its_live_reference() {
    let t = TestDir::new();
    assemble(
        &t,
        "strings",
        ".text\n.globl _start\n_start: lea message(%rip), %rax\nret\n.section hotstrings,\"aMS\",@progbits,1\nmessage: .asciz \"hello\"\n",
    );
    t.write("order", ".rodata : { strings.o(hotstrings) }\n.tdata : { *(.tdata) }\n");
    let ld = t.path("ld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &ld).unwrap();
    uncached_in(ld, t.dir.path())
        .args(["strings.o", "--gc-sections", "--section-ordering-file=order", "-o", "out"])
        .checked_as("mergeable input link");
    let headers = command_in("readelf", t.dir.path()).args(["-SW", "out"]).checked_as("headers");
    let headers = String::from_utf8_lossy(&headers.stdout);
    assert!(headers.contains(" .rodata "));
    assert!(!headers.contains(" hotstrings ") && !headers.contains(" .tdata "));
}

#[test]
fn a_sole_destination_still_routes_orphans_and_inputs_of_a_replacing_script() {
    let t = TestDir::new();
    assemble(
        &t,
        "entry",
        ".section .text.hot.entry,\"ax\"\n.globl _start\n_start: ret\n.section fastpath,\"ax\"\n.globl hot\nhot: ret\n",
    );
    t.write("order", ".text : { *(.text.hot.entry) *(fastpath) }\n");
    t.write("base", "SECTIONS { . = 0x10000; .text : { } }\n");
    let ld = t.path("ld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &ld).unwrap();
    for (args, patterns, captures_orphan) in [
        (vec![], "*(.text.hot.entry) *(fastpath)", true),
        (vec!["-T", "base"], "*(.text.hot.entry)", false),
        (vec!["-z", "keep-text-section-prefix"], "*(.text.hot.entry)", false),
        (vec![], "*(.text.hot.*)", false),
        (vec!["-z", "keep-text-section-prefix"], "*(.text.hot.*)", false),
    ] {
        t.write("order", format!(".text : {{ {patterns} }}\n"));
        uncached_in(&ld, t.dir.path())
            .args(&args)
            .args(["entry.o", "--section-ordering-file=order", "-o", "out"])
            .checked_as("single destination link");
        let headers = command_in("readelf", t.dir.path()).args(["-SW", "out"]).checked_as("headers");
        let headers = String::from_utf8_lossy(&headers.stdout);
        assert!(headers.contains(" .text "), "{args:?}");
        assert!(!headers.contains(" .text.hot.entry ") && !headers.contains(" .text.hot "), "{args:?}");
        assert_eq!(headers.contains(" fastpath "), !captures_orphan, "{args:?}");
    }
}
