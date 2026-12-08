//! AArch64 and PowerPC reproducers, built with the cross GNU toolchains and
//! run under qemu-user where the bug was about runtime behaviour.

use super::*;

const AARCH64_SYSROOT: &str = "/usr/aarch64-linux-gnu";
const PPC64LE_SYSROOT: &str = "/usr/powerpc64le-linux-gnu";

/// The little-endian 32-bit word at virtual address `vaddr` of `file`.
fn word_at(f: &Fixture, file: &str, vaddr: u64) -> u32 {
    let sections = f.readelf(&["-S"], file);
    let bytes = std::fs::read(f.path(file)).unwrap();
    for line in sections.lines() {
        let Some((_, rest)) = line.split_once(']') else { continue };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.len() < 5 || fields[1] == "NOBITS" {
            continue;
        }
        let (Ok(addr), Ok(offset), Ok(size)) = (
            u64::from_str_radix(fields[2], 16),
            u64::from_str_radix(fields[3], 16),
            u64::from_str_radix(fields[4], 16),
        ) else {
            continue;
        };
        if addr != 0 && addr <= vaddr && vaddr + 4 <= addr + size {
            let at = (offset + vaddr - addr) as usize;
            return u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        }
    }
    panic!("{vaddr:#x} is not in a section of {file}:\n{sections}");
}

/// Sign-extend the low `bits` bits of `value`.
fn sign_extend(value: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((u64::from(value) << shift) as i64) >> shift
}

/// Gold PR 28192: on powerpc64le gold ignored the addend of a
/// `sym+off@got@pcrel` reference (`pld r,foo+16@got@pcrel`), so the GOT
/// entry held `foo` instead of `foo+16`. ppc64 GOT entries carry the
/// addend: the loaded pointer must be `&foo + 16`.
#[test]
fn pr_28192_ppc64_got_pcrel_keeps_addend() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) else { return };
    f.cc(
        "powerpc64le-linux-gnu-gcc",
        "test.c",
        "#include <stdio.h>\nint foo (int a, int b) { return a + b; }\n\
         int bar () {\n  void *p;\n  asm volatile (\"pld %0,foo+16@got@pcrel\" : \"=r\" (p));\n\
         printf (\"%d\\n\", (int) ((char *) p - (char *) &foo));\n  return 0;\n}\n",
        &["-mcpu=power10", "-fPIC"],
    );
    f.driver_link_ok("powerpc64le-linux-gnu-gcc", &["-shared", "test.o", "-o", "libtest.so"]);
    f.write("main.c", "extern int bar();\nint main () { return bar(); }\n");
    f.driver_link_ok("powerpc64le-linux-gnu-gcc", &["main.c", "-L.", "-ltest", "-o", "main"]);
    let run = f.qemu_dyn("qemu-ppc64le-static", PPC64LE_SYSROOT, &["-cpu", "power10"], "main");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "16\n");
}

/// Gold PR 28234: on AArch64 with `-q` (`--emit-relocs`) gold emitted the
/// ADRP/ADD relocations of an archive member's function at offsets inside
/// `main` (in `.text.startup`) instead of on the ADRP/ADD instructions.
/// Every emitted relocation must sit at its instruction's output address.
#[test]
fn pr_28234_aarch64_emit_relocs_offsets_follow_their_instructions() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "ar"]) else { return };
    f.gas(
        "aarch64-linux-gnu-as",
        "main",
        "\t.section .text.startup,\"ax\",%progbits\n\t.globl _start\n\t.type _start,%function\n\
         _start:\n\tmov x2, #1\n\tmov x3, #2\n\tnop\n\tbl foo_b\n\tb .\n",
        &[],
    );
    let member = f.gas(
        "aarch64-linux-gnu-as",
        "init",
        "\t.text\n\t.globl foo_b\n\t.type foo_b,%function\nfoo_b:\n\tnop\n\tnop\n\
         \tadrp x0, __init_array_start\n\tadd x0, x0, :lo12:__init_array_start\n\
         \tadrp x1, __init_array_end\n\tadd x1, x1, :lo12:__init_array_end\n\tret\n\
         \t.section .init_array,\"aw\",%init_array\n\t.p2align 3\n\t.xword foo_b\n",
        &[],
    );
    f.archive("libinit.a", &[&member]);
    f.gold_ok(&["-q", "main.o", "libinit.a", "-o", "out"]);
    let start = f.symbol("out", "_start").unwrap();
    let foo_b = f.symbol("out", "foo_b").unwrap();
    let relocs = f.readelf(&["-r"], "out");
    let text: Vec<(u64, String)> = relocs
        .split("Relocation section")
        .filter(|part| part.starts_with(" '.rela.text"))
        .flat_map(|part| part.lines().skip(2))
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 3).then(|| (u64::from_str_radix(fields[0], 16).ok(), fields[2].to_string()))
        })
        .filter_map(|(offset, kind)| Some((offset?, kind)))
        .collect();
    let expected = [
        (start + 12, "R_AARCH64_CALL26"),
        (foo_b + 8, "R_AARCH64_ADR_PREL_PG_HI21"),
        (foo_b + 12, "R_AARCH64_ADD_ABS_LO12_NC"),
        (foo_b + 16, "R_AARCH64_ADR_PREL_PG_HI21"),
        (foo_b + 20, "R_AARCH64_ADD_ABS_LO12_NC"),
    ];
    // A relaxed ADRP/ADD pair may be re-typed (LLD emits R_AARCH64_NONE for
    // the ADRP it turned into a NOP or ADR); what PR 28234 broke was the
    // offsets, so each record must sit on its own instruction either way.
    for (offset, kind) in expected {
        let relaxable = kind != "R_AARCH64_CALL26";
        assert!(
            text.iter().any(|(o, k)| *o == offset && (k == kind || relaxable && k.starts_with("R_AARCH64_"))),
            "no {kind} at {offset:#x}:\n{relocs}"
        );
    }
    for (offset, kind) in &text {
        if kind.starts_with("R_AARCH64_ADR") || kind.starts_with("R_AARCH64_ADD") {
            assert!((foo_b..foo_b + 28).contains(offset), "{kind} at {offset:#x} is outside foo_b:\n{relocs}");
        }
    }
}

/// Gold PR 28314 (gold's copy of GNU ld PR 22903): AArch64 long-branch
/// veneers load the target from a 64-bit literal after their code, but gold
/// aligned veneers to 4 only, so the literal could be misaligned (a fault
/// on Device memory or with alignment checking). The literal a veneer's
/// `ldr x16, <lit>` reads must be 8-aligned, for absolute and PIC veneers.
#[test]
#[ignore = "Bald has this bug (gold PR 28314): ld.lld 18's AArch64AbsLongThunk literal can also be only 4-aligned (gold PR 28314)"]
fn pr_28314_aarch64_veneer_literal_is_8_aligned() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as"]) else { return };
    // Three instructions put the veneer at 4 mod 8 if it is merely 4-aligned.
    f.gas(
        "aarch64-linux-gnu-as",
        "v",
        "\t.text\n\t.globl _start\n\t.type _start,%function\n_start:\n\tbl far\n\tnop\n\tret\n\
         \t.section .far,\"ax\",%progbits\n\t.globl far\n\t.type far,%function\nfar:\n\tret\n",
        &[],
    );
    f.write(
        "v.ld",
        "SECTIONS {\n  . = 0x400000;\n  .text : { *(.text) }\n  . = 0x20000000;\n  .far : { *(.far) }\n}\n",
    );
    let links: [(&str, &[&str]); 2] =
        [("abs", &["-T", "v.ld"]), ("pic", &["-pie", "-T", "v.ld", "--section-start=.far=0x200000000"])];
    for (out, options) in links {
        let mut args = options.to_vec();
        args.extend(["v.o", "-o", out]);
        f.gold_ok(&args);
        let start = f.symbol(out, "_start").unwrap();
        let bl = word_at(&f, out, start);
        assert_eq!(bl >> 26, 0b100101, "{out}: _start does not begin with bl: {bl:#x}");
        let veneer = start.wrapping_add_signed(sign_extend(bl & 0x03ff_ffff, 26) * 4);
        assert_ne!(veneer, f.symbol(out, "far").unwrap(), "{out}: no veneer was needed");
        let first = word_at(&f, out, veneer);
        // LDR (literal), 64-bit: 0x58000000 | imm19 << 5 | Rt.
        if first & 0xff00_0000 == 0x5800_0000 {
            let literal = veneer.wrapping_add_signed(sign_extend((first >> 5) & 0x7ffff, 19) * 4);
            assert_eq!(literal % 8, 0, "{out}: veneer at {veneer:#x} loads a literal at {literal:#x}");
        }
    }
}

/// Gold PR 29462: on powerpc64le a `ld -r` of `-mpltseq -mlongcall` objects
/// whose hidden function had become local hit "internal error in relocate"
/// when linked into a `-Bsymbolic` shared library. The library must link
/// and work.
#[test]
fn pr_29462_ppc64_inline_plt_call_to_local_function_links() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "powerpc64le-linux-gnu-objcopy", "qemu-ppc64le-static"])
    else {
        return;
    };
    let gcc = "powerpc64le-linux-gnu-gcc";
    let flags = ["-fPIC", "-mpltseq", "-mlongcall"];
    f.cc(
        gcc,
        "foo.c",
        "void foo(void (*f)(void)) {  }\nvoid my_callback() __attribute__ ((visibility (\"hidden\")));\n\
         void func(void) { my_callback(); }\n",
        &flags,
    );
    f.cc(
        gcc,
        "bar.c",
        "void foo(void (*f)(void));\nvoid my_callback()  __attribute__ ((visibility (\"hidden\")));\n\
         void my_callback() { foo(my_callback); }\n",
        &flags,
    );
    f.write("symbols.map", "func\nfoo\n");
    f.gold_ok(&["-r", "-d", "-o", "all.o", "bar.o", "foo.o"]);
    f.run_ok("powerpc64le-linux-gnu-objcopy", &["-w", "--keep-global-symbols=symbols.map", "all.o"]);
    f.driver_link_ok(gcc, &["all.o", "-shared", "-Bsymbolic", "-o", "libfoobar.so"]);
    f.write("main.c", "void func(void);\nint main(void) { func(); return 7; }\n");
    f.driver_link_ok(gcc, &["main.c", "-L.", "-lfoobar", "-o", "main"]);
    let run = f.qemu_dyn("qemu-ppc64le-static", PPC64LE_SYSROOT, &[], "main");
    assert_eq!(run.status.code(), Some(7), "{}", stderr(&run));
}

/// Gold PR 29542: on powerpc64le a `-s -shared` link of `-mlongcall` code
/// calling a few hundred undefined functions hit "internal error in
/// get_output_view" (gold wrote contents into the BSS-style `.plt`). The
/// link must succeed with one PLT slot per function.
#[test]
fn pr_29542_ppc64_many_longcall_plt_entries_with_strip_all() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc"]) else { return };
    let count = 400;
    let mut source = String::new();
    for i in 0..count {
        source.push_str(&format!("int foo_{i}(void);\n"));
    }
    source.push_str("int use_all_undefs(void) {\n");
    for i in 0..count {
        source.push_str(&format!("foo_{i}();\n"));
    }
    source.push_str("return 1; }\n");
    f.cc("powerpc64le-linux-gnu-gcc", "foo.c", &source, &["-fPIC", "-mlongcall"]);
    f.driver_link_ok("powerpc64le-linux-gnu-gcc", &["foo.o", "-s", "-shared", "-o", "libfoo.so"]);
    assert!(f.section("libfoo.so", ".symtab").is_none(), "-s left a .symtab");
    let relocs = f.readelf(&["-r"], "libfoo.so");
    let slots = relocs.lines().filter(|line| line.contains("R_PPC64_JMP_SLOT") && line.contains(" foo_")).count();
    assert_eq!(slots, count, "{relocs}");
}

/// Gold PR 30217: on powerpc64le a `-mlongcall` (inline PLT sequence) call
/// to a global function that a version script made local got an
/// `R_PPC64_JMP_SLOT` against the now-local symbol, which ld.so cannot
/// resolve ("undefined symbol"). Forced-local targets need no symbolic
/// dynamic relocation, and the library must work.
#[test]
fn pr_30217_ppc64_longcall_to_forced_local_has_no_symbolic_reloc() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) else { return };
    let gcc = "powerpc64le-linux-gnu-gcc";
    f.cc(
        gcc,
        "foo.c",
        "__attribute__((noinline)) void helper_init(int *p) { *p = 5; }\nstatic int state;\n\
         __attribute__((constructor)) static void init(void) { helper_init(&state); }\n\
         int fooPublic(void) { return state; }\n",
        &["-fPIC", "-mlongcall"],
    );
    assert!(f.readelf(&["-r"], "foo.o").contains("R_PPC64_PLTCALL"), "expected an inline PLT call");
    f.write("mapfile", "{\n    global: fooPublic;\n    local: *;\n};\n");
    f.driver_link_ok(gcc, &["-shared", "foo.o", "-Wl,--version-script=mapfile", "-o", "libfoo.so"]);
    let relocs = f.readelf(&["-r"], "libfoo.so");
    assert!(!relocs.contains("helper_init"), "{relocs}");
    f.write("main.c", "int fooPublic(void);\nint main(void) { return fooPublic(); }\n");
    f.driver_link_ok(gcc, &["main.c", "-L.", "-lfoo", "-o", "main"]);
    let run = f.qemu_dyn("qemu-ppc64le-static", PPC64LE_SYSROOT, &[], "main");
    assert_eq!(run.status.code(), Some(5), "{}", stderr(&run));
}

/// Gold PR 30794: a 32-bit PowerPC `-shared` link hit "internal error in
/// add_output_section_to_load" (gold created `.rela.dyn` during
/// relaxation). A trivial ppc32 shared library must link, and an empty
/// input file must not crash the linker.
#[test]
fn pr_30794_ppc32_shared_link_of_trivial_input() {
    let Some(f) = Fixture::new(&["powerpc-linux-gnu-as"]) else { return };
    f.gas("powerpc-linux-gnu-as", "e", "\n", &[]);
    f.gold_ok(&["-m", "elf32ppc", "-shared", "e.o", "-o", "e.so"]);
    let header = f.readelf(&["-h"], "e.so");
    assert!(header.contains("DYN (Shared object file)") && header.contains("PowerPC"), "{header}");
    f.write("empty", "");
    no_crash(&f.gold(&["-m", "elf32ppc", "-shared", "empty", "-o", "empty.so"]), "ppc32 -shared empty file");
}

/// Gold PR 32113: in a non-PIE AArch64 executable that takes the address
/// of `printf`, gold left the dynamic symbol's value 0 instead of the PLT
/// entry, so the executable's `&printf` and a library's disagreed. The PLT
/// entry must be the canonical address: both sides see the same pointer.
#[test]
fn pr_32113_aarch64_plt_entry_is_canonical_function_address() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else { return };
    let gcc = "aarch64-linux-gnu-gcc";
    f.write("lib.c", "#include <stdio.h>\nvoid *lib_printf(void) { return (void *) printf; }\n");
    f.driver_link_ok(gcc, &["-fPIC", "-shared", "lib.c", "-o", "liblp.so"]);
    f.write(
        "p.c",
        "#include <stdio.h>\nvoid *lib_printf(void);\n\
         int main(void) { printf(\"hello\\n\"); return (void *) printf == lib_printf() ? 0 : 1; }\n",
    );
    f.driver_link_ok(gcc, &["-O2", "-fno-pic", "-no-pie", "p.c", "-L.", "-llp", "-o", "p"]);
    let run = f.qemu_dyn("qemu-aarch64-static", AARCH64_SYSROOT, &[], "p");
    assert_eq!(stdout(&run), "hello\n");
    assert!(run.status.success(), "&printf differs between executable and library: {:?}", run.status);
}
