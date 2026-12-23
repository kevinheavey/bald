//! What a link takes from the archive members it loads, and only those, and
//! from weak copies that coalescing leaves out.
#![cfg(any(target_os = "linux", windows))]

use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::dylib_commands;
use bald_test_support_macho::lld_pairs::LldPairs;
use bald_test_support_macho::macho::{have_arm64_clang, objdump};

const LC_LOAD_DYLIB: u32 = 0xc;
const LC_LOAD_WEAK_DYLIB: u32 = 0x8000_0018;

/// An archive member no reference loads names no library to auto-link: the
/// link failed to report `_x`, and loaded a library the program never
/// asked for. A loaded member's library counts, through further archives.
#[test]
fn only_loaded_members_name_libraries() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let exports = "exports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ _x ]\n";
    std::fs::rename(t.stub(exports), t.path("libX.tbd")).unwrap();
    let directory = t.path("").display().to_string();
    let used = t.asm("arm64", ".data\n.globl _used\n_used: .quad 1\n");
    let other = t.asm("arm64", ".data\n.globl _other\n_other: .quad _deep\n.linker_option \"-lDeep\"\n");
    let deep = t.asm("arm64", ".data\n.globl _deep\n_deep: .quad _x\n.linker_option \"-lX\"\n");
    let archive = t.md.archive("libA.a", &[&used, &other]);
    t.md.archive("libDeep.a", &[&deep]);
    let flags = ["-dylib", "-L", &directory];
    let unloaded = t.asm("arm64", ".data\n.quad _used, _x\n");
    t.both_fail("arm64", &[&unloaded, &archive], &flags);
    let loaded = t.asm("arm64", ".data\n.quad _used, _other\n");
    for image in t.both("arm64", &[&loaded, &archive], &flags) {
        assert!(image.has("_deep"));
        assert_eq!(dylib_commands(&image.data).iter().filter(|c| c.cmd == LC_LOAD_DYLIB).count(), 1);
    }
}

/// Whether a dylib loads weakly depends on every reference to it, also one
/// from a weak definition another copy replaced: a program whose only uses
/// were weak did not start where the library was missing.
#[test]
fn references_from_replaced_copies_decide_weak_loading() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let stub = t.stub("exports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ _new, _old ]\n");
    let first =
        t.asm("arm64", ".data\n.globl _copy\n.weak_definition _copy\n_copy: .quad 0\n.subsections_via_symbols\n");
    let weak = ".data\n.weak_reference _new\n.globl _keep\n_keep: .quad KEEP\n\
                .globl _copy\n.weak_definition _copy\n_copy: .quad COPY\n.subsections_via_symbols\n";
    for (keep, copy, command) in [("0", "_new", LC_LOAD_WEAK_DYLIB), ("_new", "_old", LC_LOAD_DYLIB)] {
        let second = t.asm("arm64", &weak.replace("KEEP", keep).replace("COPY", copy));
        for image in t.both("arm64", &[&first, &second, &stub], &["-dylib"]) {
            let commands = dylib_commands(&image.data);
            let load = commands.iter().find(|c| c.cmd == LC_LOAD_DYLIB || c.cmd == LC_LOAD_WEAK_DYLIB).unwrap();
            assert_eq!(load.cmd, command, "keep {keep}, copy {copy}");
        }
    }
}

/// A replaced weak copy may share the chosen definition's place only where
/// that begins its atom. In an object without subsections it does not, and
/// a local name of the copy reached the section's first function.
#[test]
fn a_replaced_copy_does_not_stand_for_the_whole_section_of_the_chosen_one() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let chosen =
        t.asm("arm64", ".data\n.globl _first\n_first: .quad 111\n.globl _w\n.weak_definition _w\n_w: .quad 42\n");
    let copy = t.asm(
        "arm64",
        ".data\n.p2align 3\n.globl _w\n.weak_definition _w\n_w: .quad 42\n.set _alias, _w\n\
         .globl _distance\n_distance: .quad _alias - _distance\n.subsections_via_symbols\n",
    );
    for image in t.both("arm64", &[&chosen, &copy], &["-dylib"]) {
        let distance = image.value("_distance");
        assert_eq!(image.u64(distance.wrapping_add(image.u64(distance))), 42);
    }
}

/// `-r` can merge an object whose functions have only `__eh_frame` with one
/// that has compact unwind. Functions with the same code and different
/// exception tables folded in the result, so one lost its handler.
#[test]
fn functions_only_eh_frame_describes_do_not_fold_beside_compact_unwind() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let function = |name: &str| {
        format!(
            ".text\n.p2align 4\n.private_extern {name}\n.globl {name}\n{name}:\n.cfi_startproc\n\
             .cfi_personality 155, _personality\n.cfi_lsda 16, Ltable{name}\npushq %rbp\n\
             .cfi_def_cfa_offset 16\n.cfi_offset %rbp, -16\nmovq %rsp, %rbp\n.cfi_def_cfa_register %rbp\n\
             callq _personality\npopq %rbp\nretq\n.cfi_endproc\n\
             .section __TEXT,__gcc_except_tab\n.p2align 2\nLtable{name}: .asciz \"{name}\"\n"
        )
    };
    let end = ".subsections_via_symbols\n";
    // The third pads the second as the second does the first.
    let source = [&function("_a"), &function("_b"), &function("_d"), end].concat();
    let framed = t.md.cc_for("x86_64-apple-macos10.5", "framed.s", &source);
    let compact = t.asm("x86_64", &[&function("_c"), end].concat());
    let personality = t.asm("x86_64", ".globl _personality\n_personality: retq\n");
    let merged = t.link("x86_64", false, &[&framed, &compact], &["-r", "-keep_private_externs"], true).0.unwrap();
    for flags in [&["-dylib", "--icf=all"][..], &["-dylib", "-O2"]] {
        let (image, _) = t.link_ok("x86_64", false, &[&merged, &personality], flags);
        assert_ne!(image.value("_a"), image.value("_b"), "{flags:?}");
    }
}

/// An empty function's unwind record describes no code. The function that
/// begins at its address unwinds by its own.
#[test]
fn an_empty_function_does_not_describe_the_next_one() {
    skip_unless!(have_arm64_clang());
    let t = LldPairs::new();
    let input = t.asm(
        "arm64",
        ".text\n.globl _empty\n_empty:\n.cfi_startproc\n.cfi_def_cfa_offset 48\n.cfi_endproc\n\
         .globl _next\n_next:\n.cfi_startproc\n.cfi_def_cfa_offset 160\nnop\nret\n.cfi_endproc\n\
         .subsections_via_symbols\n",
    );
    for reference in [false, true] {
        let path = t.link("arm64", reference, &[&input], &["-dylib"], true).0.unwrap();
        let text = objdump(&["--macho", "--unwind-info"], &path);
        assert!(text.contains("0x0200a000") && !text.contains("0x02003000"), "reference {reference}: {text}");
    }
}
