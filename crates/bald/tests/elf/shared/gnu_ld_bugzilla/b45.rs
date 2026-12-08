//! Batch b45: GNU ld PRs 34228-34397 (mostly RISC-V).

use super::*;

/// Assemble RISC-V (RV64) `source` with GNU as.
fn b45_rv(t: &TestDir, name: &str, source: &str) -> PathBuf {
    gas(t, "riscv64-linux-gnu-as", &[], name, source)
}

/// Assemble RISC-V (RV64) `source` with clang's integrated assembler (for
/// relocations GNU as 2.42 cannot name).
fn b45_clang_rv(t: &TestDir, name: &str, source: &str) -> PathBuf {
    cc(t, "clang", &["-target", "riscv64-linux-gnu"], name, source)
}

/// Little-endian unsigned value of `len` bytes at `va`.
fn b45_word(image: &Path, va: u64, len: usize) -> u64 {
    let bytes = bald_test_support_base::elf_tools::read_at_va(image, va, len);
    bytes.iter().rev().fold(0u64, |value, byte| value << 8 | u64::from(*byte))
}

/// Signed 32-bit little-endian word at `va`.
fn b45_i32(image: &Path, va: u64) -> i64 {
    i64::from(b45_word(image, va, 4) as u32 as i32)
}

/// Address of a symbol in `.symtab` (llvm-nm).
fn b45_sym(image: &Path, name: &str) -> u64 {
    bald_test_support_base::elf_tools::sym_addr(image, name)
}

/// (address, size) of the section `name` from `readelf -SW`.
fn b45_section(image: &Path, name: &str) -> Option<(u64, u64)> {
    let headers = readelf_stdout(&["-SW"], image);
    headers.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let at = fields.iter().position(|field| *field == name)?;
        let address = u64::from_str_radix(fields.get(at + 2)?, 16).ok()?;
        let size = u64::from_str_radix(fields.get(at + 4)?, 16).ok()?;
        Some((address, size))
    })
}

/// Target of an `auipc` at `va` paired with the I-type instruction (addi,
/// ld, lw) at `va + 4`.
fn b45_auipc_target(image: &Path, va: u64) -> u64 {
    let hi = b45_word(image, va, 4) as u32;
    let lo = b45_word(image, va + 4, 4) as u32;
    assert_eq!(hi & 0x7f, 0x17, "no auipc at {va:#x}: {hi:#010x}");
    let delta = i64::from((hi & 0xffff_f000) as i32) + i64::from((lo as i32) >> 20);
    va.wrapping_add_signed(delta)
}

/// Value of a symbol in `readelf --dyn-syms -W` output, with its type.
fn b45_dynsym(image: &Path, name: &str) -> Option<(u64, String)> {
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], image);
    symbols.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let symbol = fields.get(7)?.split('@').next()?;
        (symbol == name).then(|| (u64::from_str_radix(fields[1], 16).unwrap(), fields[3].to_string()))
    })
}

/// The dynamic relocation line at `offset` in `readelf -rW` output.
fn b45_reloc_at(image: &Path, offset: u64) -> Option<String> {
    let relocs = readelf_stdout(&["-rW"], image);
    relocs
        .lines()
        .find(|line| line.split_whitespace().next().and_then(|f| u64::from_str_radix(f, 16).ok()) == Some(offset))
        .map(str::to_string)
}

/// PR ld/34234: GNU ld ignored Tag_RISCV_atomic_abi (14), linking A6C and A7
/// objects together and dropping the tag. Checks that A6C+A7 is refused in
/// either order and that a compatible A6C+A6S link keeps atomic_abi = A6C.
#[test]
fn pr_34234_riscv_atomic_abi_attribute_is_merged() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = |name: &str, value: u32, symbol: &str| {
        b45_rv(&t, name, &format!(".attribute 14, {value}\n.text\n.globl {symbol}\n{symbol}: ret\n"))
    };
    let a6c = object("a6c.s", 1, "_start");
    let a6s = object("a6s.s", 2, "a6s_func");
    let a7 = object("a7.s", 3, "a7_func");
    let out = t.path("out");
    for inputs in [[&a6c, &a7], [&a7, &a6c]] {
        let stderr = rejected(&ld(&[], &[inputs[0].as_path(), inputs[1].as_path()], &out));
        assert!(stderr.contains("atomic"), "{stderr}");
    }
    assert_success(&ld(&[], &[&a6c, &a6s], &out));
    let attributes = readelf_stdout(&["-A"], &out);
    let tag = attributes.lines().find(|line| line.contains("Tag_unknown_14") || line.contains("atomic_abi"));
    assert!(tag.is_some_and(|line| line.contains("1 (0x1)") || line.contains("A6C")), "{attributes}");
}

/// PR ld/34235: GNU ld failed R_RISCV_GOT32_PCREL (`%gotpcrel`) with
/// "unsupported relocation". Checks that each word (addends 0, +4, -4) is the
/// offset to a GOT slot (plus addend) that holds `bar`, in an executable, and
/// that the slot gets a dynamic R_RISCV_64 against `bar` in a shared library.
#[test]
fn pr_34235_riscv_got32_pcrel_words_reach_a_got_slot() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_clang_rv(
        &t,
        "got.s",
        ".text\n.globl _start\n_start: ret\n.data\n.p2align 2\n.globl bar\nbar: .word 0\n\
         .globl p0, p4, pm4\np0: .reloc ., R_RISCV_GOT32_PCREL, bar\n.word 0\n\
         p4: .reloc ., R_RISCV_GOT32_PCREL, bar+4\n.word 0\n\
         pm4: .reloc ., R_RISCV_GOT32_PCREL, bar-4\n.word 0\n",
    );
    for shared in [false, true] {
        let image = t.path(if shared { "got.so" } else { "got.exe" });
        assert_success(&ld(if shared { &["-shared"][..] } else { &[][..] }, &[&object], &image));
        let mut slots = Vec::new();
        for (name, addend) in [("p0", 0i64), ("p4", 4), ("pm4", -4)] {
            let at = b45_sym(&image, name);
            slots.push(at.wrapping_add_signed(b45_i32(&image, at) - addend));
        }
        assert!(slots.iter().all(|slot| *slot == slots[0]), "shared={shared}: {slots:x?}");
        if shared {
            let reloc = b45_reloc_at(&image, slots[0]).unwrap_or_default();
            assert!(reloc.contains("R_RISCV_64") && reloc.contains("bar"), "{reloc}");
        } else {
            assert_eq!(b45_word(&image, slots[0], 8), b45_sym(&image, "bar"));
        }
    }
}

/// PR ld/34242: GNU ld failed R_RISCV_PLT32 (`%pltpcrel`) with "unsupported
/// relocation". Checks that the words (addends 0, +1, -1) reach `foo` in an
/// executable and `foo`'s PLT entry (with a JUMP_SLOT) in a shared library,
/// where `foo` is preemptible.
#[test]
fn pr_34242_riscv_plt32_words_reach_the_function_or_its_plt() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_clang_rv(
        &t,
        "plt.s",
        ".text\n.globl _start, foo\n_start: ret\n.type foo, @function\nfoo: ret\n.data\n.p2align 2\n\
         .globl p0, p1, pm1\np0: .reloc ., R_RISCV_PLT32, foo\n.word 0\n\
         p1: .reloc ., R_RISCV_PLT32, foo+1\n.word 0\n\
         pm1: .reloc ., R_RISCV_PLT32, foo-1\n.word 0\n",
    );
    for shared in [false, true] {
        let image = t.path(if shared { "plt.so" } else { "plt.exe" });
        assert_success(&ld(if shared { &["-shared"][..] } else { &[][..] }, &[&object], &image));
        let mut targets = Vec::new();
        for (name, addend) in [("p0", 0i64), ("p1", 1), ("pm1", -1)] {
            let at = b45_sym(&image, name);
            targets.push(at.wrapping_add_signed(b45_i32(&image, at) - addend));
        }
        assert!(targets.iter().all(|target| *target == targets[0]), "shared={shared}: {targets:x?}");
        let foo = b45_sym(&image, "foo");
        if shared {
            let (plt, size) = b45_section(&image, ".plt").expect("a .plt section");
            assert!(targets[0] >= plt && targets[0] < plt + size && targets[0] != foo, "{:#x}", targets[0]);
            let relocs = readelf_stdout(&["-rW"], &image);
            assert!(relocs.lines().any(|l| l.contains("R_RISCV_JUMP_SLOT") && l.contains("foo")), "{relocs}");
        } else {
            assert_eq!(targets[0], foo);
        }
    }
}

/// PR ld/34244: GNU ld linked a shared library whose non-PIC `auipc`/`addi`
/// (R_RISCV_PCREL_HI20/LO12_I) names an undefined external, silently computing
/// the library's own load address. Checks that the link is refused.
#[test]
fn pr_34244_riscv_shared_pcrel_hi20_to_an_external_is_refused() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object =
        b45_rv(&t, "h.s", ".text\n.globl f\nf:\n1: auipc a0, %pcrel_hi(ext)\naddi a0, a0, %pcrel_lo(1b)\nret\n");
    let stderr = rejected(&ld(&["-shared"], &[&object], &t.path("h.so")));
    assert!(stderr.contains("ext"), "{stderr}");
}

/// PR ld/34253: an R_RISCV_SET*/ADD* followed by an R_RISCV_SUB* at the same
/// offset kept only the first value. Checks every field holds
/// `(w2 + 1) - (w1 + 2)`.
#[test]
fn pr_34253_riscv_set_or_add_then_sub_at_one_offset() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let mut source =
        String::from(".text\n.globl _start\n_start: nop\nw1: nop\n.space 60\nw2: nop\n.section .rodata,\"a\"\n");
    let fields = [
        ("setsub6", ".byte", "SET6", "SUB6", 1),
        ("setsub8", ".byte", "SET8", "SUB8", 1),
        ("addsub8", ".byte", "ADD8", "SUB8", 1),
        ("setsub16", ".2byte", "SET16", "SUB16", 2),
        ("addsub16", ".2byte", "ADD16", "SUB16", 2),
        ("setsub32", ".4byte", "SET32", "SUB32", 4),
        ("addsub32", ".4byte", "ADD32", "SUB32", 4),
        ("addsub64", ".8byte", "ADD64", "SUB64", 8),
    ];
    for (name, directive, first, sub, _) in fields {
        source.push_str(&format!(
            ".globl {name}\n{name}: {directive} 0\n.reloc {name}, R_RISCV_{first}, w2+1\n\
             .reloc {name}, R_RISCV_{sub}, w1+2\n"
        ));
    }
    let object = b45_rv(&t, "case.s", &source);
    let image = t.path("case.exe");
    assert_success(&ld(&[], &[&object], &image));
    let difference = (b45_sym(&image, "w2") + 1).wrapping_sub(b45_sym(&image, "w1") + 2);
    for (name, _, first, _, size) in fields {
        let mask = if first == "SET6" { 0x3f } else { u64::MAX >> (64 - 8 * size) };
        let value = b45_word(&image, b45_sym(&image, name), size);
        assert_eq!(value & mask, difference & mask, "{name}");
    }
}

/// PR ld/34254: with GNU_PROPERTY_NO_COPY_ON_PROTECTED on the executable's
/// object, GNU ld still copied a shared library's protected data. Checks that
/// `la a0, x` against protected `x` is refused rather than given a copy.
#[test]
fn pr_34254_riscv_no_copy_on_protected_property_refuses_the_copy() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let provider = b45_rv(
        &t,
        "p.s",
        ".section .rodata,\"a\"\n.globl x\n.protected x\n.type x,@object\n.p2align 6\nx: .dword 1\n.size x,8\n",
    );
    let library = t.path("libp.so");
    assert_success(&ld(&["-shared"], &[&provider], &library));
    let consumer = b45_rv(
        &t,
        "c.s",
        ".section .note.gnu.property,\"a\"\n.p2align 3\n.4byte 4\n.4byte 8\n.4byte 5\n.asciz \"GNU\"\n\
         .4byte 2\n.4byte 0\n.p2align 3\n\
         .text\n.globl _start\n.type _start,@function\n_start: la a0, x\nret\n",
    );
    let out = ld(&[], &[&consumer, &library], &t.path("e"));
    let stderr = rejected(&out);
    assert!(stderr.contains("protected"), "{stderr}");
}

/// PR ld/34259: GNU ld gave an executable's `la a0, x` a copy relocation for
/// a shared library's protected data `x`. Checks the link is refused (as for
/// every protected copy), while an ordinary `x` still gets R_RISCV_COPY.
#[test]
fn pr_34259_riscv_copy_of_protected_data_is_refused() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let consumer = b45_rv(&t, "c.s", ".text\n.globl _start\n.type _start,@function\n_start: la a0, x\nret\n");
    for protected in [false, true] {
        let provider = b45_rv(
            &t,
            "p.s",
            &format!(
                ".data\n.globl x\n{}\n.type x,@object\nx: .dword 1\n.size x,8\n",
                if protected { ".protected x" } else { "" }
            ),
        );
        let library = t.path("libp.so");
        assert_success(&ld(&["-shared"], &[&provider], &library));
        let image = t.path("e");
        let out = ld(&[], &[&consumer, &library], &image);
        if protected {
            let stderr = rejected(&out);
            assert!(stderr.contains("protected"), "{stderr}");
        } else {
            assert_success(&out);
            assert!(readelf_stdout(&["-rW"], &image).contains("R_RISCV_COPY"));
        }
    }
}

/// PR ld/34266: a `.variant_cc` IFUNC versioned as `foo@@VER_1` and called
/// through a JUMP_SLOT lacked DT_RISCV_VARIANT_CC. Checks the tag is present.
#[test]
fn pr_34266_riscv_versioned_variant_cc_ifunc_sets_the_dynamic_tag() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_rv(
        &t,
        "case.s",
        ".text\n.global foo\n.type foo, %gnu_indirect_function\n.variant_cc foo\n.symver foo, foo@@@VER_1\n\
         foo:\ncall foo\nret\n",
    );
    write(&t, "ver.script", "VER_1 { global: foo; local: *; };\n");
    let script = t.path("ver.script");
    let image = t.path("case.so");
    assert_success(&ld(&["-shared", "--version-script", script.to_str().unwrap()], &[&object], &image));
    let relocs = readelf_stdout(&["-rW"], &image);
    assert!(relocs.lines().any(|l| l.contains("R_RISCV_JUMP_SLOT") && l.contains("foo")), "{relocs}");
    let dynamic = readelf_stdout(&["-dW"], &image);
    assert!(dynamic.contains("VARIANT_CC") || dynamic.contains("0x0000000070000001"), "{dynamic}");
}

/// PR ld/34267: objects using x3 as the global pointer (Tag_RISCV_x3_reg_usage
/// 1) and as a temporary (3) linked without complaint. Checks the mix is
/// refused in final and relocatable links, while two GP users link.
#[test]
fn pr_34267_riscv_conflicting_x3_reg_usage_is_refused() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = |name: &str, value: u32, symbol: &str| {
        b45_rv(&t, name, &format!(".attribute 16, {value}\n.text\n.globl {symbol}\n{symbol}: ret\n"))
    };
    let gp1 = object("gp1.s", 1, "_start");
    let gp2 = object("gp2.s", 1, "gp2_func");
    let tmp = object("tmp.s", 3, "tmp_func");
    let out = t.path("out");
    rejected(&ld(&[], &[&gp1, &gp2, &tmp], &out));
    rejected(&ld(&["-r"], &[&gp1, &tmp], &out));
    assert_success(&ld(&[], &[&gp1, &gp2], &out));
}

/// PR ld/34270: in a PIE, `auipc`/`addi` taking the address of a shared
/// library's function (with a call beside it) was not given the canonical
/// PLT address. Checks the materialized address is foo's (non-zero) `.dynsym`
/// value and foo has a JUMP_SLOT.
#[test]
fn pr_34270_riscv_pie_pcrel_address_of_import_is_canonical_plt() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let provider = b45_rv(&t, "p.s", ".text\n.globl foo\n.type foo,@function\nfoo: ret\n");
    let library = t.path("libp.so");
    assert_success(&ld(&["-shared"], &[&provider], &library));
    let consumer = b45_rv(
        &t,
        "c.s",
        ".text\n.globl _start\n.type _start,@function\n_start:\n1: auipc a0, %pcrel_hi(foo)\n\
         addi a0, a0, %pcrel_lo(1b)\ncall foo\nret\n",
    );
    let image = t.path("e");
    assert_success(&ld(&["-pie"], &[&consumer, &library], &image));
    let (value, _) = b45_dynsym(&image, "foo").expect("foo in .dynsym");
    assert_ne!(value, 0, "foo has no canonical address");
    assert_eq!(b45_auipc_target(&image, b45_sym(&image, "_start")), value);
    let relocs = readelf_stdout(&["-rW"], &image);
    assert!(relocs.lines().any(|l| l.contains("R_RISCV_JUMP_SLOT") && l.contains("foo")), "{relocs}");
}

/// PR ld/34350: on ppc32, a PC-relative data word naming a local IFUNC
/// pointed at the resolver (PIE, shared) or at a stub that other references
/// did not use. Checks that, in executables, PIEs and libraries, the
/// PC-relative word and an absolute word name the same address, which is not
/// the resolver.
#[test]
fn pr_34350_ppc32_pc_relative_ifunc_reference_is_canonical() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc-linux-gnu-as",
        &["-a32"],
        "p.s",
        ".text\n.globl _start\n_start: blr\n.p2align 2\n.type ifunc, %gnu_indirect_function\nifunc: blr\n\
         .section .rodata\n.p2align 2\n.globl rel\nrel: .4byte ifunc - .\n.data\n.globl abs\nabs: .4byte ifunc\n",
    );
    for mode in ["-no-pie", "-pie", "-shared"] {
        let image = t.path("out");
        assert_success(&ld(&["-m", "elf32ppclinux", mode], &[&object], &image));
        let big_endian = |va: u64| {
            let bytes = bald_test_support_base::elf_tools::read_at_va(&image, va, 4);
            u32::from_be_bytes(bytes.try_into().unwrap())
        };
        let rel = b45_sym(&image, "rel");
        let target = rel.wrapping_add_signed(i64::from(big_endian(rel) as i32)) & 0xffff_ffff;
        let abs = b45_sym(&image, "abs");
        let pointer = match b45_reloc_at(&image, abs) {
            Some(reloc) if reloc.contains("R_PPC_RELATIVE") => {
                u64::from_str_radix(reloc.split_whitespace().last().unwrap(), 16).unwrap()
            }
            Some(reloc) => panic!("{mode}: abs is not the canonical address: {reloc}"),
            None => u64::from(big_endian(abs)),
        };
        assert_eq!(target, pointer, "{mode}: PC-relative and absolute addresses of ifunc differ");
        assert_ne!(target, b45_sym(&image, "ifunc"), "{mode}: the PC-relative word names the resolver");
    }
}

/// PR ld/34362: MinGW `.rsrc` merging failed ("multiple non-default
/// manifests") when the default manifest (language 0) met a program's own.
/// Checks that the link succeeds in either order and keeps the program's
/// manifest.
#[test]
fn pr_34362_mingw_default_manifest_yields_to_the_programs() {
    if !have(&["x86_64-w64-mingw32-windres", "x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let manifest = |name: &str, language: &str, marker: &str| {
        write(
            &t,
            &format!("{name}.rc"),
            &format!(
                "LANGUAGE {language}\n1 24\nBEGIN\n  \"<assembly xmlns=\"\"urn:schemas-microsoft-com:asm.v1\"\" \
                 manifestVersion=\"\"1.0\"\"><!--{marker}--></assembly>\"\nEND\n"
            ),
        );
        checked(Command::new("x86_64-w64-mingw32-windres").current_dir(t.dir.path()).args([
            format!("{name}.rc"),
            "-o".into(),
            format!("{name}.o"),
        ]));
        t.path(&format!("{name}.o"))
    };
    let default = manifest("default", "0, 0", "default-manifest");
    let user = manifest("user", "9, 1", "program-manifest");
    let start = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "s.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: xor %eax, %eax\nret\n",
    );
    for order in [[&user, &default], [&default, &user]] {
        let image = t.path("m.exe");
        assert_success(&ld(&["-m", "i386pep"], &[&start, order[0], order[1]], &image));
        let bytes = std::fs::read(&image).unwrap();
        let has = |needle: &[u8]| bytes.windows(needle.len()).any(|window| window == needle);
        assert!(has(b"program-manifest"), "the program's manifest was dropped");
        assert!(!has(b"default-manifest"), "the default manifest was kept");
    }
}

/// PR ld/34364: `--dependency-file` wrote paths with spaces unescaped, which
/// Make splits. Checks the space is escaped in both target and prerequisite.
#[test]
fn pr_34364_dependency_file_escapes_spaces() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("foo bar")).unwrap();
    let object = gas(&t, "as", &[], "foo bar/e.s", ".text\n.globl _start\n_start: ret\n");
    let deps = t.path("foo bar/foo.d");
    let dependency = format!("--dependency-file={}", deps.display());
    assert_success(&ld(&[&dependency], &[&object], &t.path("foo bar/foo")));
    let text = std::fs::read_to_string(&deps).unwrap();
    assert!(text.contains("foo\\ bar/e.o") && text.contains("foo\\ bar/foo"), "{text}");
    assert!(!text.contains("foo bar/"), "unescaped space: {text}");
}

/// PR ld/34397: with relaxation shrinking an earlier output section whose
/// successor's address is `.`, GNU ld placed an `aligned(0x1000)` RV32
/// function at a misaligned address. Checks both aligned functions keep their
/// alignment.
#[test]
fn pr_34397_riscv_relaxation_keeps_function_alignment() {
    if !have(&["riscv64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let mut source = String::from("#define INIT __attribute__((section(\".init.text\"), noinline))\n");
    for index in 0..30 {
        source.push_str(&format!("INIT void init{index}(void) {{ asm volatile(\"\"); }}\n"));
    }
    source.push_str(
        "INIT __attribute__((aligned(128))) void init_aligned(void) { asm volatile(\"\"); }\n\
         INIT void init30(void) { asm volatile(\"\"); }\n\
         __attribute__((aligned(0x1000), noinline)) void protected_execute(void) { volatile int x = 1; (void)x; }\n",
    );
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-march=rv32imac", "-mabi=ilp32", "-ffunction-sections", "-O2"],
        "test.c",
        &source,
    );
    write(
        &t,
        "link.ld",
        "OUTPUT_ARCH(riscv)\nSECTIONS {\n  . = 0x80000000;\n  .init : { *(.init.text) }\n\
         .text . : { *(.text*) }\n  /DISCARD/ : { *(.riscv.attributes) *(.comment) *(.note*) *(.eh_frame*) }\n}\n",
    );
    let script = t.path("link.ld");
    let image = t.path("test.elf");
    assert_success(&ld(&["-m", "elf32lriscv", "-T", script.to_str().unwrap(), "--relax"], &[&object], &image));
    assert_eq!(b45_sym(&image, "init_aligned") % 128, 0);
    assert_eq!(b45_sym(&image, "protected_execute") % 0x1000, 0);
}

/// PR ld/34252: in a shared library, a default-visible IFUNC whose address is
/// taken both PC-relatively and through a data word got two different
/// addresses (PLT stub vs. resolved implementation). Checks they agree, or
/// that the link is refused.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34252): RISC-V -shared default-visibility IFUNC: auipc takes PLT stub, .quad gets R_RISCV_64 to IFUNC -> two addresses (GNU-mode emulation)"]
fn pr_34252_riscv_shared_default_ifunc_has_one_address() {
    b45_ifunc_address_agrees(
        ".text\n.type foo_impl,@function\nfoo_impl: ret\n.type foo_resolver,@function\nfoo_resolver:\n\
         1: auipc a0, %pcrel_hi(foo_impl)\naddi a0, a0, %pcrel_lo(1b)\nret\n\
         .globl foo\n.type foo, %gnu_indirect_function\n.set foo, foo_resolver\n\
         .globl user\n.type user,@function\nuser:\n2: auipc a0, %pcrel_hi(foo)\naddi a0, a0, %pcrel_lo(2b)\nret\n\
         .section .data.rel.ro,\"aw\",@progbits\n.globl p\np: .quad foo\n",
    );
}

/// PR ld/34258: with `.got.plt` placed more than 2 GiB above `.plt`, GNU ld's
/// PLT `auipc`/`ld` wrapped to 0xffffffff9000xxxx. Checks that the link is
/// refused, or that the PLT entry really loads its `.got.plt` slot.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34258): RISC-V PLT slot out of auipc range: links silently with wrapped PLT auipc/ld"]
fn pr_34258_riscv_plt_slot_out_of_auipc_range() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_rv(&t, "caller.s", ".text\n.globl caller\n.type caller,@function\ncaller: call ext\nret\n");
    write(
        &t,
        "over.ld",
        "PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); dynamic PT_DYNAMIC FLAGS(6); }\n\
         SECTIONS {\n  . = 0xffc0;\n  .text : { *(.text .text.*) } :text\n  . = 0x10000;\n\
         .plt : { *(.plt) *(.iplt) } :text\n  .rela.dyn : { *(.rela.dyn) } :text\n\
         .rela.plt : { *(.rela.plt) } :text\n  .dynsym : { *(.dynsym) } :text\n\
         .dynstr : { *(.dynstr) } :text\n  .hash : { *(.hash) } :text\n  .gnu.hash : { *(.gnu.hash) } :text\n\
         . = 0x90000000;\n  .got.plt : AT(0x30000) { *(.got.plt) } :data\n  .got : AT(0x30100) { *(.got) } :data\n\
         .dynamic : AT(0x30200) { *(.dynamic) } :data :dynamic\n}\n",
    );
    let image = t.path("over.so");
    let script = t.path("over.ld");
    let out = ld(&["-shared", "-T", script.to_str().unwrap()], &[&object], &image);
    if out.status.code() == Some(1) {
        no_crash(&out);
        return;
    }
    assert_success(&out);
    let (plt, _) = b45_section(&image, ".plt").expect("a .plt section");
    let (got_plt, _) = b45_section(&image, ".got.plt").expect("a .got.plt section");
    // The first entry follows the 32-byte header and loads `.got.plt[2]`.
    assert_eq!(b45_auipc_target(&image, plt + 32), got_plt + 16, "ext@plt loads the wrong slot");
}

/// PR ld/34256: as PR 34252, for a protected IFUNC, which no other module can
/// preempt: the PC-relative address and the data word must agree.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34256): RISC-V -shared protected IFUNC: same address split (LLD mode correct)"]
fn pr_34256_riscv_shared_protected_ifunc_has_one_address() {
    b45_ifunc_address_agrees(
        ".text\n.type foo_impl,@function\nfoo_impl: ret\n.type foo_resolver,@function\nfoo_resolver:\n\
         1: auipc a0, %pcrel_hi(foo_impl)\naddi a0, a0, %pcrel_lo(1b)\nret\n\
         .globl foo\n.protected foo\n.type foo, %gnu_indirect_function\n.set foo, foo_resolver\n\
         .globl user\n.type user,@function\nuser:\n2: auipc a0, %pcrel_hi(foo)\naddi a0, a0, %pcrel_lo(2b)\nret\n\
         .section .data.rel.ro,\"aw\",@progbits\n.globl p\np: .quad foo\n",
    );
}

/// PR ld/34262: GNU ld dropped the addend of R_RISCV_TLSDESC_HI20
/// (`%tlsdesc_hi(tls+4)`), giving the R_RISCV_TLSDESC addend 0. Checks the
/// library is refused or matches one naming `tls_off` (= tls + 4).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34262): RISC-V R_RISCV_TLSDESC drops addend (tls+4 -> 0)"]
fn pr_34262_riscv_tlsdesc_keeps_its_addend() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let source = |target: &str, tbss: &str| {
        format!(
            ".text\n.option norvc\n.globl _start\n_start:\n.Ltls:\n.reloc ., R_RISCV_TLSDESC_HI20, {target}\n\
             auipc a0, 0\n.reloc ., R_RISCV_TLSDESC_LOAD_LO12, .Ltls\nld t0, 0(a0)\n\
             .reloc ., R_RISCV_TLSDESC_ADD_LO12, .Ltls\naddi a0, a0, 0\n\
             .reloc ., R_RISCV_TLSDESC_CALL, .Ltls\njalr t0, 0(t0)\nret\n.section .tbss,\"awT\",@nobits\n{tbss}"
        )
    };
    let addend = b45_clang_rv(&t, "addend.s", &source("tls+4", "tls: .zero 8\n"));
    let control = b45_clang_rv(&t, "control.s", &source("tls_off", "tls: .zero 4\ntls_off: .zero 4\n"));
    b45_same_tls_output(&t, &addend, &control, &["-rW"]);
}

/// PR ld/34263: `la.tls.gd a0, tls+4` in a shared library got the GOT
/// DTPREL word of plain `tls`. Checks the GOT matches the `tls_off` control.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34263): RISC-V TLS GD GOT DTPREL word ignores addend"]
fn pr_34263_riscv_tls_gd_keeps_its_addend() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = |target: &str, tbss: &str| {
        format!(
            ".text\n.globl _start\n_start:\nla.tls.gd a0, {target}\ncall __tls_get_addr\nret\n\
             .section .tbss,\"awT\",@nobits\n{tbss}"
        )
    };
    let addend = b45_rv(&t, "addend.s", &source("tls+4", "tls: .zero 8\n"));
    let control = b45_rv(&t, "control.s", &source("tls_off", "tls: .zero 4\ntls_off: .zero 4\n"));
    b45_same_tls_output(&t, &addend, &control, &["-x", ".got"]);
}

/// PR ld/34265: an R_RISCV_SET_ULEB128 with no R_RISCV_SUB_ULEB128 at the
/// same offset was linked, writing a truncated absolute address. Checks the
/// unpaired relocation is refused (as ld.lld does).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34265): RISC-V unpaired SET_ULEB128 accepted, truncated absolute value written (lld refuses)"]
fn pr_34265_riscv_unpaired_set_uleb128_is_refused() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_rv(
        &t,
        "u.s",
        ".text\n.globl _start\n_start:\nw1: nop\nw2: ret\n\
         .section .alloc,\"a\"\n.reloc ., R_RISCV_SET_ULEB128, w2+120\n.byte 0x7f\n",
    );
    rejected(&ld(&[], &[&object], &t.path("u.exe")));
    rejected(&ld(&["-shared"], &[&object], &t.path("u.so")));
}

/// PR ld/34264: `la.tls.ie a0, tls+4` in a shared library got an
/// R_RISCV_TLS_TPREL64 with addend 0. Checks it matches the `tls_off`
/// control.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34264): RISC-V R_RISCV_TLS_TPREL64 addend 0 instead of 4"]
fn pr_34264_riscv_tls_ie_keeps_its_addend() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = |target: &str, tbss: &str| {
        format!(
            ".text\n.globl _start\n_start:\nla.tls.ie a0, {target}\nadd a0, a0, tp\nret\n\
             .section .tbss,\"awT\",@nobits\n{tbss}"
        )
    };
    let addend = b45_rv(&t, "addend.s", &source("tls+4", "tls: .zero 8\n"));
    let control = b45_rv(&t, "control.s", &source("tls_off", "tls: .zero 4\ntls_off: .zero 4\n"));
    b45_same_tls_output(&t, &addend, &control, &["-rW"]);
}

/// PR ld/34268: with `v1 { global: *; local: foo3; };` the exact `local:
/// foo3` did not hide the non-default alias `foo3@v1` from `.symver`, though
/// an exact name outranks the `*` wildcard (and `v1 { local: foo3; }` hides
/// it). Checks foo3 is not exported, while `global: *` alone exports it.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34268): GNU mode: foo3@v1 stays exported under `v1 { global: *; local: foo3; }` (LLD mode hides it)"]
fn pr_34268_riscv_exact_local_beats_global_wildcard_for_symver_alias() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_rv(
        &t,
        "d.s",
        ".text\n.globl foo3_impl\n.type foo3_impl,@function\n.symver foo3_impl, foo3@v1, remove\nfoo3_impl: ret\n\
         .globl _start\n.type _start,@function\n_start: ret\n",
    );
    for (map, exported) in [("v1 { global: *; };", true), ("v1 { global: *; local: foo3; };", false)] {
        write(&t, "v.map", map);
        let script = t.path("v.map");
        let image = t.path("d.so");
        assert_success(&ld(&["-shared", "--version-script", script.to_str().unwrap()], &[&object], &image));
        assert_eq!(b45_dynsym(&image, "foo3").is_some(), exported, "{map}");
    }
}

/// Link a shared library from `source` (defining IFUNC `foo`, `user` taking
/// `&foo` with auipc/addi and `p: .quad foo`) and check both addresses agree
/// at run time: either the link is refused, or `p`'s dynamic relocation
/// yields the same address that `user` computes.
fn b45_ifunc_address_agrees(source: &str) {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = b45_rv(&t, "ifunc.s", source);
    let image = t.path("ifunc.so");
    let out = ld(&["-shared"], &[&object], &image);
    if out.status.code() == Some(1) {
        no_crash(&out);
        return;
    }
    assert_success(&out);
    let direct = b45_auipc_target(&image, b45_sym(&image, "user"));
    let reloc = b45_reloc_at(&image, b45_sym(&image, "p")).expect("a dynamic relocation for p");
    if reloc.contains("R_RISCV_RELATIVE") {
        let addend = u64::from_str_radix(reloc.split_whitespace().last().unwrap(), 16).unwrap();
        assert_eq!(addend, direct, "{reloc}");
    } else {
        assert!(reloc.contains("R_RISCV_64") && reloc.contains("foo"), "{reloc}");
        // The loader gives `p` foo's dynamic symbol value, which must be the
        // same plain function address `user` computes, not an IFUNC result.
        let (value, kind) = b45_dynsym(&image, "foo").expect("foo in .dynsym");
        assert!(kind == "FUNC" && value == direct, "foo is {kind} {value:#x}, user takes {direct:#x}");
    }
}
/// Link `addend` and `control` as shared libraries; unless `addend` is
/// refused, both must give the same `readelf <args>` output.
fn b45_same_tls_output(t: &TestDir, addend: &Path, control: &Path, args: &[&str]) {
    let control_image = t.path("control.so");
    assert_success(&ld(&["-shared"], &[control], &control_image));
    let image = t.path("addend.so");
    let out = ld(&["-shared"], &[addend], &image);
    if out.status.code() == Some(1) {
        no_crash(&out);
        return;
    }
    assert_success(&out);
    assert_eq!(readelf_stdout(args, &image), readelf_stdout(args, &control_image), "the addend was dropped");
}
