//! Relocatable (`-r`) links.

use super::*;

/// Gold PR 11350: `ld -r` wrote `.symver` names such as
/// `__divdi3@GLIBC_2.4` without their version, so the output held two
/// plain `__divdi3` symbols and lost `other@@VER_2`. A relocatable link must
/// keep the versioned names as GNU ld does.
#[test]
fn pr_11350_relocatable_link_keeps_versioned_symbol_names() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "divdi3",
        r#"
	.text
	.globl __divdi3
	.type __divdi3,@function
__divdi3:
	ret
	.size __divdi3, .-__divdi3
	.symver __divdi3, __divdi3@GLIBC_2.4
	.globl other
	.type other,@function
other:
	ret
	.symver other, other@@VER_2
"#,
    );
    f.gold_ok(&["-r", "divdi3.o", "-o", "out.o"]);
    let symtab = f.readelf(&["-s"], "out.o");
    let names: Vec<&str> = symtab.lines().filter_map(|line| line.split_whitespace().nth(7)).collect();
    for name in ["__divdi3", "__divdi3@GLIBC_2.4", "other", "other@@VER_2"] {
        assert_eq!(names.iter().filter(|n| **n == name).count(), 1, "want exactly one {name}:\n{symtab}");
    }
}

/// Gold PR 11466: linking a kernel `built-in.o` with `ld -r` from inputs
/// that contribute no objects (an empty archive) hit an internal error in
/// queue_middle_tasks. GNU ld writes an empty relocatable object.
#[test]
fn pr_11466_relocatable_link_of_empty_archive() {
    let Some(f) = Fixture::native(&["ar"]) else { return };
    f.run_ok("ar", &["rcs", "empty.a"]);
    f.gold_ok(&["-m", "elf_x86_64", "-r", "-o", "built-in.o", "empty.a"]);
    let header = f.readelf(&["-h"], "built-in.o");
    assert!(header.contains("REL (Relocatable file)") && header.contains("X86-64"), "{header}");
}

/// Gold PR 12256: `-r --gc-sections --entry=bar` gave "cannot mix -r with
/// --gc-sections" followed by an internal error in do_layout. GNU ld
/// garbage-collects from the entry symbol: `bar` and the `foo` it calls stay,
/// the unreferenced function goes.
#[test]
fn pr_12256_relocatable_gc_sections_from_entry() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "void foo(void) { }\n", &["-ffunction-sections"]);
    f.cc("gcc", "bar.c", "void foo(void);\nvoid bar(void) { foo(); }\n", &["-ffunction-sections"]);
    f.cc("gcc", "unused.c", "void unused(void) { }\n", &["-ffunction-sections"]);
    let out = f.gold(&["-r", "--gc-sections", "--entry=bar", "foo.o", "bar.o", "unused.o", "-o", "r.o"]);
    assert!(out.status.success(), "-r --gc-sections failed:\n{}", stderr(&out));
    let syms = f.nm(&[], "r.o");
    assert!(syms.contains(" T bar") && syms.contains(" T foo"), "{syms}");
    assert!(!syms.contains("unused"), "unreferenced function kept:\n{syms}");
}
