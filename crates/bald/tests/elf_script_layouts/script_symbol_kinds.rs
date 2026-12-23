//! What a symbol that only a script defines is: a number or an address, a
//! function or its resolver, ARM code or Thumb.
#![cfg(target_os = "linux")]
use super::target_harness::{Personality, TARGETS, Target, X86_64, check_output};

/// The length between two symbols the linker makes is a number. Bald did not
/// know the operands when no object names them, took the length for an
/// address, and a PIE added its load address to it at startup.
#[test]
fn a_length_between_linker_made_symbols_does_not_move_with_a_pie() {
    let source = r#"
        #include <stdio.h>
        extern char image_size[], count[];
        extern int main(int, char **);
        __attribute__((section("myset"), used)) long set[3] = {1, 2, 3};
        char *volatile size = image_size, *volatile entries = count;
        int main(int argc, char **argv) {
            printf("%d %ld\n", (long)size > 0 && (long)size < 0x1000000, (long)entries);
        }"#;
    let script = "image_size = _end - __executable_start; count = (__stop_myset - __start_myset) / 8;";
    let files = [("a.c", source), ("s.ld", script)];
    let args = ["-fPIE", "-pie", "a.c", "s.ld"];
    check_output(&[X86_64], Personality::Gnu, &files, &args, "1 3");
    check_output(&TARGETS, Personality::Lld, &files, &args, "1 3");
}

/// Cortex-M runs only Thumb code. Its objects say so in `.ARM.attributes`,
/// and a script that discards that section got an ARM veneer, an illegal
/// instruction.
#[test]
fn veneers_follow_attributes_that_a_script_discards() {
    let target = Target {
        cc: "arm-linux-gnueabihf-gcc",
        gnu_ld: "/opt/bald-test/binutils-2.44-arm-linux-gnueabihf/bin/arm-linux-gnueabihf-ld",
        runner: &["qemu-arm-static", "-cpu", "cortex-m4"],
    };
    let source = ".syntax unified\n.cpu cortex-m4\n.thumb\n.text\n.globl _start\n.type _start,%function\n\
        _start: mov r0, #1\n bl in_ram\n mov r7, #1\n svc 0\n\
        .section .ramtext,\"ax\",%progbits\n.type in_ram,%function\nin_ram: subs r0, #1\n bx lr\n";
    let script = "SECTIONS { .text 0x8000000 : { *(.text) } .ramtext 0x20000000 : { *(.ramtext) }
         /DISCARD/ : { *(.ARM.attributes .note* .data .bss) } }";
    let args = ["-nostdlib", "-static", "-Wl,--build-id=none", "-T", "s.ld", "a.s"];
    check_output(&[target], Personality::Lld, &[("a.s", source), ("s.ld", script)], &args, "");
}

/// An alias of an IFUNC that replaces a library's function is an IFUNC too.
/// Bald exported it as the function it replaces, at the resolver's address,
/// so the library called the resolver.
#[test]
fn an_ifunc_alias_replaces_a_library_function_as_an_ifunc() {
    let library = "int foo(void) { return 1; } int call(void) { return foo(); }";
    let source = r#"
        #include <stdio.h>
        int call(void), foo(void);
        static int impl(void) { return 42; }
        static void *resolve(void) { return impl; }
        int my_foo(void) __attribute__((ifunc("resolve")));
        int main(void) { printf("%d %d\n", call(), foo()); }"#;
    let dir = bald_test_support_drivers::scratch_dir();
    std::fs::write(dir.join("lib.c"), library).unwrap();
    let shared = dir.join("libfoo.so");
    let built = std::process::Command::new("gcc")
        .current_dir(&*dir)
        .args(["-shared", "-fPIC", "lib.c", "-o", "libfoo.so"])
        .status();
    if !built.is_ok_and(|status| status.success()) {
        eprintln!("skipping: gcc missing");
        return;
    }
    let shared = shared.to_str().unwrap();
    let rpath = format!("-Wl,-rpath,{}", dir.display());
    for pie in ["-pie", "-no-pie"] {
        let args = ["-fPIE", pie, "a.c", "s.ld", shared, &rpath];
        let files = [("a.c", source), ("s.ld", "foo = my_foo;")];
        check_output(&[X86_64], Personality::Gnu, &files, &args, "42 42");
    }
}
