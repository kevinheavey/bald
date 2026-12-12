//! AArch64: relaxed sections and the Cortex-A53 erratum 843419 fix.

use super::*;
use bald_test_support_host_tools::skip_unless;

const SYSROOT: &str = "/usr/aarch64-linux-gnu";

fn have_sysroot() -> bool {
    let ok = std::path::Path::new(SYSROOT).join("lib").exists();
    if !ok {
        eprintln!("skipping: no {SYSROOT} sysroot");
    }
    ok
}

/// A function `name` whose ADRP sits at page offset 0xff8 followed by the
/// erratum 843419 sequence (load/store, ALU, store through the ADRP base)
/// that stores 9 at `data+0x100`, a getter `get_<name>` for that slot, and
/// `data` 2 MiB into `.bss` so ADR cannot reach it.
fn erratum_source(name: &str, data: &str) -> String {
    format!(
        "\t.text\n\t.balign 4096\n\t.globl {name}\n\t.type {name}, %function\n{name}:\n\tb 1f\n\
         \t.space 0xff4\n1:\tadrp x0, {data}\n\tstr xzr, [x0, :lo12:{data}]\n\tmov x8, 9\n\
         \tstr x8, [x0, :lo12:{data} + 0x100]\n\tret\n\t.size {name}, .-{name}\n\
         \t.globl get_{name}\n\t.type get_{name}, %function\nget_{name}:\n\tadrp x0, {data}\n\
         \tldr x0, [x0, :lo12:{data} + 0x100]\n\tret\n\t.size get_{name}, .-get_{name}\n\
         \t.bss\n\t.space 0x200000\n\t.balign 8\n\t.hidden {data}\n\t.globl {data}\n{data}:\n\t.space 0x200\n"
    )
}

/// The erratum site of `name` from [`erratum_source`] in `file` (its ADRP
/// at `name + 0xff8`) was rewritten.
#[track_caller]
fn assert_function_fixed(f: &Fixture, file: &str, name: &str) {
    let site = f.symbol(file, name).unwrap_or_else(|| panic!("no {name} in {file}")) + 0xff8;
    assert_erratum_fixed(f, file, name, site);
}

/// The erratum sequence whose ADRP is at `site` in `file` was rewritten:
/// the ADRP became an ADR, or the final store moved to a stub.
#[track_caller]
fn assert_erratum_fixed(f: &Fixture, file: &str, name: &str, site: u64) {
    let first = f.word_at(file, site);
    let fourth = f.word_at(file, site + 12);
    let adr = first & 0x9f00_0000 == 0x1000_0000;
    let branch = fourth & 0xfc00_0000 == 0x1400_0000;
    assert!(adr || branch, "{name}: erratum 843419 site at {site:#x} left as is ({first:#010x} .. {fourth:#010x})");
}

/// Gold PR 21430: a section that grew a stub table (became a relaxed
/// section) was written at its old offset, on top of the following
/// `.text.bar`, so `foo` lay inside `bar`. `foo` must follow `bar` and
/// hold its branch, and `bar` must keep its contents.
#[test]
fn pr_21430_relaxed_section_is_not_written_over_its_neighbour() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    f.gas(
        "aarch64-linux-gnu-as",
        "t",
        ".globl _start, foo, bar\n.section \".text.start\", \"ax\"\n_start:\n    bl foo\n    .space 0x7000000\n\
         .section \".text.bar\", \"ax\"\nbar:\n    .space 0x1000000\n    .size bar, .-bar\n\
         .section \".text.foo\", \"ax\"\nfoo:\n    b _start\n",
        &[],
    );
    f.gold_ok(&["t.o", "-o", "t"]);
    let (bar, size) = f.symbol_with_size("t", "bar").expect("no bar");
    let foo = f.symbol("t", "foo").expect("no foo");
    assert_eq!(size, 0x100_0000);
    assert!(foo >= bar + size, "foo {foo:#x} lies inside bar {bar:#x}+{size:#x}");
    let insn = f.word_at("t", foo);
    assert_eq!(insn & 0xfc00_0000, 0x1400_0000, "foo does not hold its branch: {insn:#010x}");
    assert_eq!(f.word_at("t", bar), 0, "bar was overwritten");
    assert_eq!(f.word_at("t", bar + size - 4), 0, "bar was overwritten");
}

/// Gold PR 21491: with --fix-cortex-a53-843419 the erratum stub was copied
/// from the unrelocated store when the stub table belonged to a section
/// relocated first, so `str x8, [x0, #256]` became `str x8, [x0]`. The
/// store must keep its relocated offset wherever it ends up.
#[test]
fn pr_21491_erratum_stub_keeps_relocated_store_offset() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    f.gas(
        "aarch64-linux-gnu-as",
        "first",
        "\t.section .last, \"xa\", %progbits\n\t.align 2\n\t.global fn\n\t.type fn, %function\nfn:\tret\n\t.size fn, .-fn\n",
        &[],
    );
    f.gas(
        "aarch64-linux-gnu-as",
        "e",
        "\t.text\n\t.global main\n\t.type main, %function\nmain:\n\tb e843419\n\t.size main, .-main\n\
         \t.section .e843419, \"xa\"\n\t.align 2\n\t.global e843419\n\t.type e843419, %function\ne843419:\n\
         \tsub sp, sp, #16\n\tmov x7, 13\n\tstr w7, [sp,12]\n\tb e843419_1\n\t.fill 4072,1,0\n\
         e843419_1:\n\tadrp x0, data0\n\tstr x7, [x0,12]\n\tmov x8, 9\n\tstr x8, [x0, :lo12:data0 + 0x100]\n\
         \tadd x0, x1, x5\n\tadd sp, sp, 16\n\tret\n\t.size e843419, .-e843419\n\
         \t.data\ndata0:\n\t.fill 512,1,255\n",
        &[],
    );
    f.write(
        "e.t",
        "SECTIONS\n{\n  .text 0x400000 : { *(.text) }\n  .e843419 0x2000000 : { *(.e843419) *(.last) }\n\
         .data 0x4000000 : { *(.data) }\n  .bss : { *(.bss) }\n}\n",
    );
    f.gold_ok(&["--fix-cortex-a53-843419", "-e", "main", "first.o", "e.o", "-o", "e", "--script=e.t"]);
    // The site is at 0x2000ff8 (page offset 0xff8): ADR cannot reach
    // 0x4000000, so the fix must use a stub.
    assert_eq!(f.symbol("e", "e843419_1"), Some(0x2000ff8));
    let bytes = f.section_bytes("e", ".e843419");
    let words: Vec<u32> = bytes.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
    // str x8, [x0, #256] and the offset-less str x8, [x0].
    assert!(words.contains(&0xf900_8008), "str x8, [x0, #256] is gone: {words:x?}");
    assert!(!words.contains(&0xf900_0008), "the stub holds the unrelocated str x8, [x0]");
    assert_erratum_fixed(&f, "e", "e843419_1", 0x2000ff8);
}

/// Gold PR 21868: linking a shared library (`-shared -X -EL
/// -maarch64linux --fix-cortex-a53-843419` with the crt objects) hit an
/// internal error in fix_errata_and_relocate_erratum_stubs. The link must
/// succeed, fix the erratum site and the library must work.
#[test]
fn pr_21868_erratum_fix_in_shared_library_link() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else {
        return;
    };
    skip_unless!(have_sysroot());
    f.gas("aarch64-linux-gnu-as", "internal", &erratum_source("e1", "d1"), &[]);
    let crt = |name: &str| f.stdout("aarch64-linux-gnu-gcc", &[&format!("-print-file-name={name}")]).trim().to_string();
    let (crtbegin, crtend, crtn) = (crt("crtbeginS.o"), crt("crtendS.o"), crt("crtn.o"));
    f.gold_ok(&[
        "--build-id",
        "--hash-style=gnu",
        "-shared",
        "-X",
        "-EL",
        "-maarch64linux",
        "--fix-cortex-a53-843419",
        "-o",
        "libtest.so",
        &crtbegin,
        "-h",
        "libtest.so",
        "internal.o",
        &crtend,
        &crtn,
    ]);
    assert_function_fixed(&f, "libtest.so", "e1");
    f.write("main.c", "void e1(void);\nlong get_e1(void);\nint main(void) { e1(); return get_e1() == 9 ? 0 : 1; }\n");
    f.driver_link_ok("aarch64-linux-gnu-gcc", &["main.c", "-L.", "-ltest", "-Wl,-rpath,.", "-o", "main"]);
    let out = f.qemu("qemu-aarch64-static", SYSROOT, "main");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
}

/// Gold PR 22233: gold segfaulted in relocate_erratum_stub when the section
/// owning the erratum stub table needed an erratum fix itself (the first
/// fix for PR 21868 got the view offset wrong). Erratum sites in several
/// objects of a shared library must all be fixed and work.
#[test]
fn pr_22233_erratum_fixes_in_stub_table_owner_section() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else {
        return;
    };
    skip_unless!(have_sysroot());
    f.gas("aarch64-linux-gnu-as", "a", &erratum_source("e1", "d1"), &[]);
    f.gas("aarch64-linux-gnu-as", "b", &erratum_source("e2", "d2"), &[]);
    f.driver_link_ok(
        "aarch64-linux-gnu-gcc",
        &["-shared", "-Wl,--fix-cortex-a53-843419", "a.o", "b.o", "-o", "liberr.so"],
    );
    assert_function_fixed(&f, "liberr.so", "e1");
    assert_function_fixed(&f, "liberr.so", "e2");
    f.write(
        "main.c",
        "void e1(void), e2(void);\nlong get_e1(void), get_e2(void);\n\
         int main(void) { e1(); e2(); return get_e1() == 9 && get_e2() == 9 ? 0 : 1; }\n",
    );
    f.driver_link_ok("aarch64-linux-gnu-gcc", &["main.c", "-L.", "-lerr", "-Wl,-rpath,.", "-o", "main"]);
    let out = f.qemu("qemu-aarch64-static", SYSROOT, "main");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
}
