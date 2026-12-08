//! x86 (x86-64 and i386) output checks: section flag mixing, stack notes,
//! PLT reach, GOT load relaxation, OS/ABI marking, diagnostics, string
//! merging, `.rela.plt` links and compressed debug input.

use super::*;

/// The section header index of `name` in `file`, from `readelf -S`.
fn section_index(f: &Fixture, file: &str, name: &str) -> Option<usize> {
    f.readelf(&["-S"], file).lines().find_map(|line| {
        let (index, rest) = line.trim_start().strip_prefix('[')?.split_once(']')?;
        (rest.split_whitespace().next() == Some(name)).then(|| index.trim().parse().ok()).flatten()
    })
}

/// The `sh_info` field of section `name` in `file`, from `readelf -S`.
fn section_info(f: &Fixture, file: &str, name: &str) -> Option<usize> {
    f.readelf(&["-S"], file).lines().find_map(|line| {
        let rest = line.split_once(']')?.1;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        // Name Type Address Off Size ES [Flg] Lk Inf Al: Inf is second last.
        (fields.first() == Some(&name)).then(|| fields[fields.len() - 2].parse().ok()).flatten()
    })
}

/// A linker script that puts `.plt` near 64 KiB and `.got.plt` above
/// 4 GiB, so a PLT entry's `jmp *disp32(%rip)` cannot reach its GOT slot.
const FAR_GOT_SCRIPT: &str = "SECTIONS {\n  . = 0x10000 + SIZEOF_HEADERS;\n\
    .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n  .hash : { *(.hash) }\n\
    .gnu.hash : { *(.gnu.hash) }\n  .rela.dyn : { *(.rela.dyn) }\n  .rela.plt : { *(.rela.plt) }\n\
    .plt : { *(.plt) }\n  .text : { *(.text) }\n  . = 0x100000000;\n\
    .dynamic : { *(.dynamic) }\n  .got : { *(.got) }\n  .got.plt : { *(.got.plt) }\n}\n";

/// Link `obj` into `lib.so` with [`FAR_GOT_SCRIPT`]. The link must either
/// be rejected (gold's fix: "PC-relative offset overflow in PLT entry") or
/// every RIP-relative `jmp *` in `.plt` must land inside `.got.plt`.
#[track_caller]
fn assert_plt_reaches_got_or_rejected(f: &Fixture, obj: &str) {
    f.write("far.t", FAR_GOT_SCRIPT);
    let out = f.gold(&["-shared", "-T", "far.t", "-o", "lib.so", obj]);
    if !out.status.success() {
        rejected(&out, "PLT entry out of reach of .got.plt");
        return;
    }
    let (got, _, size) = f.section("lib.so", ".got.plt").expect(".got.plt");
    let plt = f.objdump(&["-d", "-j", ".plt"], "lib.so");
    let mut jumps = 0;
    for line in plt.lines().filter(|line| line.contains("jmp") && line.contains("(%rip)")) {
        jumps += 1;
        let target = line.rsplit_once('#').and_then(|(_, t)| t.split_whitespace().next()).unwrap();
        let target = u64::from_str_radix(target, 16).unwrap();
        assert!(
            (got..got + size).contains(&target),
            "PLT jump reads {target:#x}, outside .got.plt {got:#x}+{size:#x} (silently truncated):\n{plt}"
        );
    }
    assert!(jumps > 0, "no RIP-relative PLT jumps:\n{plt}");
}

/// Gold PR 17556: an empty `.foo` without flags and an allocated `.foo`
/// in a `-shared` link hit an internal error in
/// add_output_section_to_load. Mixing SHF_ALLOC and flagless sections of
/// one name must link.
#[test]
fn pr_17556_alloc_and_flagless_same_name_link() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("test", "\t.section .foo,\"\"\n");
    f.asm("data", "\t.section .foo,\"\"\n\t.byte 1\n");
    f.asm("test2", "\t.section .foo,\"a\"\nbar:\n\t.byte 2\n");
    for inputs in [["test.o", "test2.o"], ["test2.o", "test.o"], ["data.o", "test2.o"], ["test2.o", "data.o"]] {
        let out = f.gold(&["-shared", "-o", "test.so", inputs[0], inputs[1]]);
        no_crash(&out, "mixed .foo flags");
        assert!(out.status.success(), "{inputs:?}: {}", stderr(&out));
    }
}

/// Gold PR 17578: gold warned "requires executable stack" for an input
/// needing one even when `-z execstack` was given. With `-z execstack`
/// there must be no warning and the stack must be executable.
#[test]
fn pr_17578_z_execstack_does_not_warn() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "s", ".text\n.globl _start\n_start: ret\n", &["--64", "--execstack"]);
    let out = f.gold_ok(&["-z", "execstack", "-o", "s", "s.o"]);
    assert_eq!(stderr(&out).trim(), "", "unexpected diagnostics");
    let stack = f.readelf(&["-l"], "s");
    let stack = stack.lines().find(|line| line.contains("GNU_STACK")).expect("GNU_STACK");
    assert!(stack.contains("RWE"), "{stack}");
}

/// Gold PR 17593: with `.got.plt` more than 2 GiB from `.plt` (a
/// large-model library), gold wrote PLT entries whose `jmp *disp32(%rip)`
/// could not reach their GOT slots, and the program crashed. The link
/// must fail or produce PLT entries that reach `.got.plt`.
#[test]
#[ignore = "Bald shares gold PR 17593: PLT GOT displacement silently truncated when .got.plt is >2 GiB away"]
fn pr_17593_large_model_plt_reaches_far_got() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "gap",
        "\t.text\n\t.globl bar\n\t.type bar,@function\nbar:\n.L2:\n\tleaq .L2(%rip), %rcx\n\
         \tmovabsq $_GLOBAL_OFFSET_TABLE_-.L2, %r11\n\tmovabsq $puts@PLTOFF, %rax\n\
         \taddq %r11, %rcx\n\taddq %rcx, %rax\n\tjmp *%rax\n\t.size bar, .-bar\n",
    );
    assert_plt_reaches_got_or_rejected(&f, "gap.o");
}

/// Gold PR 17619: gold did not check the PC-relative offset from a PLT
/// entry to its GOT slot, so a library whose GOT was over 2 GiB from the
/// PLT crashed at run time. The overflow must be diagnosed (or the slot
/// reached).
#[test]
#[ignore = "Bald shares gold PR 17619: no overflow check on the PLT entry's GOT displacement"]
fn pr_17619_plt_got_offset_overflow_is_diagnosed() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("foo", "\t.text\n\t.globl foo\n\t.type foo,@function\nfoo:\n\tjmp puts@PLT\n\t.size foo, .-foo\n");
    assert_plt_reaches_got_or_rejected(&f, "foo.o");
}

/// Gold PR 17640: gold kept `mov foo@GOT(%reg), %reg` as a GOT load for a
/// local symbol where GNU ld converts it to `lea foo@GOTOFF(%reg), %reg`
/// and drops the GOT entry. The load must become an `lea`.
#[test]
#[ignore = "Bald shares gold PR 17640: R_386_GOT32X mov against a local symbol is not relaxed to lea"]
fn pr_17640_i386_local_got_load_becomes_lea() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas(
        "as",
        "lea2",
        "\t.text\n\t.type foo, @function\nfoo:\n\tret\n\t.size foo, .-foo\n\t.globl bar\n\
         \t.type bar, @function\nbar:\n\tmovl foo@GOT(%ecx), %eax\n\t.size bar, .-bar\n",
        &["--32"],
    );
    f.gold_ok(&["-m", "elf_i386", "-shared", "-o", "lea2.so", "lea2.o"]);
    let dis = f.objdump(&["-dw"], "lea2.so");
    let bar = dis.split_once("<bar>:").expect("bar").1;
    let insn = bar.lines().find(|line| line.contains(':')).unwrap();
    assert!(insn.contains("lea "), "GOT load not converted to lea: {insn}");
}

/// Gold PR 17641: gold kept `mov foo@GOTPCREL(%rip), %reg` as a GOT load
/// for a local symbol where GNU ld converts it to `lea foo(%rip), %reg`.
/// The load must become an `lea` of `foo` with no GOT relocation left.
#[test]
fn pr_17641_x86_64_local_gotpcrel_load_becomes_lea() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas(
        "as",
        "lea2",
        "\t.text\n\t.type foo, @function\nfoo:\n\tret\n\t.size foo, .-foo\n\t.globl bar\n\
         \t.type bar, @function\nbar:\n\tmovq foo@GOTPCREL(%rip), %rax\n\t.size bar, .-bar\n",
        &["--64", "-mrelax-relocations=no"],
    );
    f.gold_ok(&["-shared", "-o", "lea2.so", "lea2.o"]);
    let dis = f.objdump(&["-dw"], "lea2.so");
    let bar = dis.split_once("<bar>:").expect("bar").1;
    let insn = bar.lines().find(|line| line.contains(':')).unwrap();
    assert!(insn.contains("lea ") && insn.contains("<foo>"), "GOT load not converted to lea foo: {insn}");
    let relocs = f.readelf(&["-r"], "lea2.so");
    assert!(!relocs.contains("R_X86_64_RELATIVE") && !relocs.contains("GLOB_DAT"), "{relocs}");
}

/// Gold PR 17735: gold left OS/ABI as System V for outputs using IFUNC or
/// STB_GNU_UNIQUE symbols. GNU ld marks them ELFOSABI_GNU, which loaders
/// use to recognise the GNU extensions.
#[test]
fn pr_17735_ifunc_and_unique_set_osabi_gnu() {
    let Some(f) = Fixture::native(&["as", "gcc"]) else { return };
    f.cc(
        "gcc",
        "libb.c",
        "void new_sd_get_seats(void);\n\
         static void (*resolve_sd_get_seats(void)) (void) { return new_sd_get_seats; }\n\
         void sd_get_seats(void) __attribute__((ifunc(\"resolve_sd_get_seats\")));\n",
        &["-fpic"],
    );
    f.asm(
        "type",
        "\t.data\n\t.globl unique_global\n\t.type unique_global,%gnu_unique_object\n\
         unique_global:\n\t.byte 0x0\n\t.size unique_global,1\n",
    );
    for obj in ["libb.o", "type.o"] {
        f.gold_ok(&["-shared", "-o", "out.so", obj]);
        let header = f.readelf(&["-h"], "out.so");
        let osabi = header.lines().find(|line| line.contains("OS/ABI")).unwrap();
        assert!(osabi.contains("UNIX - GNU"), "{obj}: {osabi}");
    }
}

/// Gold PR 17942: with `-z text` gold only said "read-only segment has
/// dynamic relocations", without naming the input. The diagnostic must
/// identify the object, section and symbol responsible.
#[test]
fn pr_17942_z_text_error_names_the_input() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "foo", "\t.text\n\t.globl foo\nfoo:\n\t.byte 0\n\t.globl bar\nbar:\n\t.dc.a foo\n", &["--32"]);
    let out = f.gold(&["-m", "elf_i386", "-z", "text", "-shared", "-o", "libfoo.so", "foo.o"]);
    let text = rejected(&out, "-z text with a text relocation");
    for needle in ["foo.o", ".text", "foo"] {
        assert!(text.contains(needle), "diagnostic lacks {needle:?}:\n{text}");
    }
}

/// Gold PR 18010: with `-O2` gold tail-merged a string into another in a
/// `.rodata.str1.8` section, leaving it misaligned, so 8-byte loads (on
/// PowerPC64, DS-form offsets) read the wrong bytes. A string referenced
/// from an 8-aligned merge section must stay 8-aligned and intact.
#[test]
fn pr_18010_merged_strings_keep_section_alignment() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "t1",
        "\t.text\n\t.globl f\nf:\n\tleaq .LC121(%rip), %rax\n\tret\n\
         \t.section .rodata.str1.8,\"aMS\",@progbits,1\n\t.p2align 3\n.LC121:\n\t.string \".cfi_startproc\"\n",
    );
    f.asm("t2", "\t.section .rodata.str1.8,\"aMS\",@progbits,1\n\t.p2align 3\n\t.string \"\\t.cfi_startproc\"\n");
    f.gold_ok(&["-shared", "-O2", "-o", "t.so", "t1.o", "t2.o"]);
    let dis = f.objdump(&["-dw"], "t.so");
    let lea = dis.lines().find(|line| line.contains("lea ")).expect("lea");
    let target = lea.rsplit_once('#').and_then(|(_, t)| t.split_whitespace().next()).unwrap();
    let target = u64::from_str_radix(target, 16).unwrap();
    assert_eq!(target % 8, 0, "string at {target:#x} lost its 8-byte alignment: {lea}");
    let (addr, offset, size) = f.section("t.so", ".rodata").expect(".rodata");
    assert!((addr..addr + size).contains(&target), "{lea}");
    let bytes = std::fs::read(f.path("t.so")).unwrap();
    let at = (offset + target - addr) as usize;
    assert_eq!(&bytes[at..at + 15], b".cfi_startproc\0");
}

/// Gold PR 18182: gold set `sh_info` of `.rel.plt`/`.rela.plt` to the
/// `.plt` section, while GNU ld (and the gABI's SHF_INFO_LINK use) points
/// it at `.got.plt`, the section the relocations apply to.
#[test]
fn pr_18182_rela_plt_info_is_got_plt() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "extern void bar(void);\nvoid foo(void) { bar(); }\n";
    f.cc("gcc", "x.c", source, &["-O2", "-fPIC"]);
    f.cc("gcc", "x32.c", source, &["-m32", "-O2", "-fPIC"]);
    for (emulation, obj, rel) in [("elf_x86_64", "x.o", ".rela.plt"), ("elf_i386", "x32.o", ".rel.plt")] {
        f.gold_ok(&["-m", emulation, "--emit-relocs", "-shared", "-o", "x.so", obj]);
        let got_plt = section_index(&f, "x.so", ".got.plt").expect(".got.plt");
        assert_eq!(section_info(&f, "x.so", rel), Some(got_plt), "{emulation}:\n{}", f.readelf(&["-S"], "x.so"));
    }
}

/// Gold PR 18321: gold could not read SHF_COMPRESSED (zlib-gabi) input
/// debug sections ("not null terminated" warnings, then an internal
/// error). Compressed inputs must be decompressed and relocated: the
/// program runs and its DWARF names `main` at its address.
#[test]
fn pr_18321_shf_compressed_debug_input() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "x.c",
        "#include <stdio.h>\nint main(void) { printf(\"hello world\\n\"); return 0; }\n",
        &["-g", "-Wa,--compress-debug-sections=zlib-gabi"],
    );
    assert!(f.readelf(&["-S"], "x.o").lines().any(|l| l.contains(".debug_info") && l.contains(" C ")));
    f.driver_link_ok("gcc", &["-o", "x", "x.o"]);
    assert_eq!(stdout(&f.exec("x")), "hello world\n");
    let info = f.stdout("readelf", &["--debug-dump=info", "x"]);
    assert!(info.contains(": main") && !info.contains("Warning"), "{info}");
    let main = f.symbol("x", "main").expect("main");
    let lines = f.stdout("objdump", &["--dwarf=decodedline", "x"]);
    assert!(lines.contains(&format!("{main:#x}")), "no line entry at main {main:#x}:\n{lines}");
}
