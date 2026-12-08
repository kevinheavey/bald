//! Target specifics: PowerPC `__tls_get_addr` forwarders, x86 IBT PLTs and
//! note segments, and AArch64 TLS LE and LO19 relocations.

use super::*;

/// Gold PR 22602: a ppc64le shared library that defines an alias
/// `__tls_get_addr_opt` of a local `__tls_get_addr` interceptor and uses
/// general-dynamic TLS hit "internal error in relocate" because no PLT
/// stub was made for the forwarded `__tls_get_addr` call. The link must
/// succeed with the TLS call going through a PLT call stub.
#[test]
fn pr_22602_ppc64_tls_get_addr_forwarder() {
    let Some(f) = Fixture::new(&["powerpc64le-linux-gnu-gcc", "powerpc64le-linux-gnu-objdump"]) else { return };
    f.cc(
        "powerpc64le-linux-gnu-gcc",
        "asan.c",
        "__thread int a;\nvoid __interceptor_scandir64() { a = 0; }\nvoid __interceptor___tls_get_addr() {}\n\
         __attribute__((alias(\"__interceptor___tls_get_addr\"))) void __tls_get_addr_opt();\n",
        &["-O2", "-fPIC"],
    );
    f.gold_ok(&["-shared", "asan.o", "-o", "asan.so"]);
    let relocs = f.readelf(&["-r"], "asan.so");
    assert!(
        relocs.lines().any(|line| line.contains("R_PPC64_JMP_SLOT") && line.contains("__tls_get_addr")),
        "no PLT slot for __tls_get_addr:\n{relocs}"
    );
    let disasm = f.stdout("powerpc64le-linux-gnu-objdump", &["-d", "asan.so"]);
    let body: Vec<&str> = disasm
        .lines()
        .skip_while(|line| !line.ends_with("<__interceptor_scandir64>:"))
        .take_while(|line| !line.is_empty())
        .collect();
    let call = body.iter().find(|line| line.contains("\tbl ")).unwrap_or_else(|| panic!("no call:\n{disasm}"));
    assert!(call.contains("tls_get_addr"), "TLS call does not go to a __tls_get_addr stub: {call}\n{disasm}");
}

/// The GNU property note marking IBT and SHSTK (`desc_align` is 8 for
/// ELFCLASS64 and 4 for ELFCLASS32), then `_start` calling `foo` twice
/// through the PLT.
fn ibt_main(endbr: &str, align: u32, desc: u32, call: &str) -> String {
    format!(
        "\t.section \".note.gnu.property\", \"a\"\n\t.p2align {align}\n\t.long 4, {desc}, 5\n\t.asciz \"GNU\"\n\
         \t.long 0xc0000002, 4, 3\n\t.p2align {align}\n\t.text\n\t.globl _start\n_start:\t{endbr}\n\
         \tcall {call}\n\tcall {call}\n\tret\n"
    )
}

/// Check an IBT link: the IBT property survives, the call goes to a
/// `.plt.sec` entry that starts with ENDBR, and the lazy `.plt` entries
/// do too.
fn check_ibt_plt(f: &Fixture, exe: &str, endbr: [u8; 4]) {
    let notes = f.readelf(&["-n"], exe);
    assert!(notes.contains("IBT"), "IBT property dropped:\n{notes}");
    let (sec_addr, _, sec_size) = f.section(exe, ".plt.sec").unwrap_or_else(|| panic!("no .plt.sec"));
    assert!(sec_size >= 16, ".plt.sec too small: {sec_size}");
    let plt_sec = f.section_bytes(exe, ".plt.sec");
    assert_eq!(plt_sec[..4], endbr, "first .plt.sec entry: {plt_sec:02x?}");
    let plt = f.section_bytes(exe, ".plt");
    assert_eq!(plt[16..20], endbr, "lazy PLT entry: {plt:02x?}");
    let (text_addr, _, _) = f.section(exe, ".text").unwrap();
    let text = f.section_bytes(exe, ".text");
    assert_eq!(text[4], 0xe8, "{text:02x?}");
    let rel = i32::from_le_bytes(text[5..9].try_into().unwrap());
    let target = (text_addr + 9).wrapping_add_signed(rel.into());
    assert_eq!(target, sec_addr, "call does not go to the .plt.sec entry");
}

/// Gold PR 22915: gold had no Intel CET support: with inputs marked IBT it
/// still made PLT entries without ENDBR64, so indirect branches to them
/// fault under IBT. The x86-64 output must keep the IBT property and use
/// the IBT PLT (`endbr64` in `.plt` and `.plt.sec`).
#[test]
fn pr_22915_x86_64_ibt_plt() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("lib", "\t.text\n\t.globl foo\n\t.type foo,@function\nfoo:\tendbr64\n\tret\n");
    f.gold_ok(&["-shared", "lib.o", "-o", "libibt.so"]);
    f.asm("main", &ibt_main("endbr64", 3, 16, "foo@PLT"));
    f.gold_ok(&["main.o", "libibt.so", "-o", "ibt"]);
    check_ibt_plt(&f, "ibt", [0xf3, 0x0f, 0x1e, 0xfa]);
}

/// Gold PR 22915 (the i386 part, which gold never implemented): with IBT
/// inputs the i386 output must keep the property and use `endbr32` PLT
/// entries.
#[test]
fn pr_22915_i386_ibt_plt() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "lib", "\t.text\n\t.globl foo\n\t.type foo,@function\nfoo:\tendbr32\n\tret\n", &["--32"]);
    f.gold_ok(&["-m", "elf_i386", "-shared", "lib.o", "-o", "libibt.so"]);
    f.gas("as", "main", &ibt_main("endbr32", 2, 12, "foo"), &["--32"]);
    f.gold_ok(&["-m", "elf_i386", "main.o", "libibt.so", "-o", "ibt"]);
    check_ibt_plt(&f, "ibt", [0xf3, 0x0f, 0x1e, 0xfb]);
}

/// Gold PR 23535: on ELFCLASS64 the 8-byte aligned NT_GNU_PROPERTY_TYPE_0
/// note went into the same 4-byte aligned PT_NOTE as NT_GNU_ABI_TAG and the
/// build ID, where glibc ignores it. Notes must be split into PT_NOTE
/// segments by alignment, the property note in an 8-aligned one.
#[test]
fn pr_23535_property_note_in_8_aligned_pt_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "notes",
        "\t.section .note.ABI-tag,\"a\",@note\n\t.p2align 2\n\t.long 4, 16, 1\n\t.asciz \"GNU\"\n\t.long 0, 3, 2, 0\n\
         \t.section \".note.gnu.property\", \"a\"\n\t.p2align 3\n\t.long 4, 16, 5\n\t.asciz \"GNU\"\n\
         \t.long 0xc0000002, 4, 3\n\t.p2align 3\n\t.text\n\t.globl _start\n_start:\tret\n",
    );
    f.gold_ok(&["--build-id", "notes.o", "-o", "notes"]);
    let headers = f.readelf(&["-l"], "notes");
    let notes: Vec<(u64, u64, u64)> = headers
        .lines()
        .filter(|line| line.trim_start().starts_with("NOTE "))
        .map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
            (hex(fields[1]), hex(fields[4]), hex(fields[fields.len() - 1]))
        })
        .collect();
    let segment_of = |name: &str| {
        let (_, offset, _) = f.section("notes", name).unwrap_or_else(|| panic!("no {name}"));
        *notes
            .iter()
            .find(|(start, size, _)| (*start..start + size).contains(&offset))
            .unwrap_or_else(|| panic!("{name} at {offset:#x} is in no PT_NOTE:\n{headers}"))
    };
    let property = segment_of(".note.gnu.property");
    assert_eq!(property.2, 8, "property note in a PT_NOTE aligned to {}:\n{headers}", property.2);
    let abi = segment_of(".note.ABI-tag");
    assert_eq!(abi.2, 4, "{headers}");
    assert_ne!(abi, property, "{headers}");
}

/// Gold PR 22969: gold lacked the AArch64 TLS LE relocations
/// `R_AARCH64_TLSLE_LDST{8,16,32,64}_TPREL_LO12[_NC]` that LLVM uses when
/// folding the low part of a TP offset into the load. Loads through them
/// must read the right TLS variables.
#[test]
fn pr_22969_aarch64_tlsle_ldst_relocations() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else {
        return;
    };
    f.gas(
        "aarch64-linux-gnu-as",
        "tls",
        "\t.section .tdata,\"awT\",@progbits\n\t.p2align 3\n\t.zero 0x28\nv8:\t.byte 0x12\n\t.p2align 1\n\
         v16:\t.hword 0x3456\n\t.p2align 2\nv32:\t.word 0x789abcde\n\t.p2align 3\nv64:\t.xword 0x1122334455667788\n\
         \t.text\n\t.globl get8, get16, get32, get64\n\
         get8:\tmrs x1, tpidr_el0\n\tadd x1, x1, :tprel_hi12:v8\n\tldrb w0, [x1, :tprel_lo12_nc:v8]\n\tret\n\
         get16:\tmrs x1, tpidr_el0\n\tadd x1, x1, :tprel_hi12:v16\n\tldrh w0, [x1, :tprel_lo12_nc:v16]\n\tret\n\
         get32:\tmrs x1, tpidr_el0\n\tadd x1, x1, :tprel_hi12:v32\n\tldr w0, [x1, :tprel_lo12:v32]\n\tret\n\
         get64:\tmrs x1, tpidr_el0\n\tadd x1, x1, :tprel_hi12:v64\n\tldr x0, [x1, :tprel_lo12_nc:v64]\n\tret\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let relocs = f.readelf(&["-r"], "tls.o");
    for kind in ["LDST8_TPREL_LO12_NC", "LDST16_TPREL_LO12_NC", "LDST32_TPREL_LO12", "LDST64_TPREL_LO12_NC"] {
        assert!(relocs.contains(&format!("R_AARCH64_TLSLE_{kind}")), "{kind}:\n{relocs}");
    }
    f.cc(
        "aarch64-linux-gnu-gcc",
        "main.c",
        "#include <stdio.h>\nunsigned get8(void), get16(void), get32(void);\nunsigned long get64(void);\n\
         int main(void) { printf(\"%x %x %x %lx\\n\", get8(), get16(), get32(), get64()); return 0; }\n",
        &["-O2"],
    );
    for (exe, extra) in [("tls-static", "-static"), ("tls-dyn", "-no-pie")] {
        f.driver_link_ok("aarch64-linux-gnu-gcc", &[extra, "main.o", "tls.o", "-o", exe]);
        let out = f.qemu("qemu-aarch64-static", "/usr/aarch64-linux-gnu", exe);
        assert_eq!(stdout(&out), "12 3456 789abcde 1122334455667788\n", "{exe}: {}", stderr(&out));
    }
}

/// Gold PR 23557: for `R_AARCH64_LD_PREL_LO19` (`ldr x0, val1` with a
/// literal address) gold wrote an invalid instruction (0x59000800), and
/// `R_AARCH64_GOT_LD_PREL19` hit an internal error. `ldr`/`ldrsw` literal
/// loads and a GOT literal load must read the right values.
#[test]
fn pr_23557_aarch64_ld_prel_lo19() {
    let Some(f) = Fixture::new(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) else {
        return;
    };
    f.gas(
        "aarch64-linux-gnu-as",
        "lo19",
        "\t.text\n\t.globl f1, f2, f3, f4\n\t.p2align 2\nf1:\tldr x0, val1\n\tret\nf2:\tldrsw x0, val2\n\tret\n\
         f3:\tldr w0, val3\n\tret\nf4:\tldr x0, :got:val1\n\tret\n\t.comm val1,8,8\n\t.comm val2,4,4\n\t.comm val3,4,4\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let relocs = f.readelf(&["-r"], "lo19.o");
    assert!(relocs.contains("R_AARCH64_LD_PREL_LO19") && relocs.contains("R_AARCH64_GOT_LD_PREL19"), "{relocs}");
    f.cc(
        "aarch64-linux-gnu-gcc",
        "main.c",
        "#include <stdio.h>\nextern long val1;\nextern int val2, val3;\n\
         long f1(void);\nlong f2(void);\nint f3(void);\nlong *f4(void);\n\
         int main(void) {\n  val1 = 0x123456789abcL; val2 = -5; val3 = 77;\n\
         printf(\"%lx %ld %d %d\\n\", f1(), f2(), f3(), f4() == &val1);\n  return 0;\n}\n",
        &["-O2", "-fno-pie"],
    );
    f.driver_link_ok("aarch64-linux-gnu-gcc", &["-no-pie", "main.o", "lo19.o", "-o", "lo19"]);
    let out = f.qemu("qemu-aarch64-static", "/usr/aarch64-linux-gnu", "lo19");
    assert_eq!(stdout(&out), "123456789abc -5 77 1\n", "{}", stderr(&out));
}
