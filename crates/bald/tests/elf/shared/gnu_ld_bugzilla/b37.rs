//! Batch b37: GNU ld PRs 30499-31009.

use super::*;

/// The address of `name` in `nm` output, if listed.
fn b37_symbol(symbols: &str, name: &str) -> Option<u64> {
    symbols.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == name).then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

/// `(name, start, target)` of each AArch64 `adrp x16; add x16, x16, #imm;
/// br x16` veneer in `objdump -d` output.
fn b37_aarch64_veneers(disassembly: &str) -> Vec<(String, u64, u64)> {
    let mut veneers = Vec::new();
    let mut current: Option<(String, u64)> = None;
    let mut page = None;
    for line in disassembly.lines() {
        if let Some(header) = line.strip_suffix(">:") {
            let (address, name) = header.split_once(" <").unwrap();
            current = Some((name.to_owned(), u64::from_str_radix(address, 16).unwrap()));
            page = None;
            continue;
        }
        let Some((name, start)) = &current else { continue };
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 4 {
            continue;
        }
        let operands = fields[3].trim();
        match fields[2].trim() {
            "adrp" => {
                let value = operands.split(", ").nth(1).unwrap().split_whitespace().next().unwrap();
                page = Some(u64::from_str_radix(value, 16).unwrap());
            }
            "add" if page.is_some() => {
                let offset = operands.rsplit("#0x").next().unwrap();
                let target = page.take().unwrap() + u64::from_str_radix(offset, 16).unwrap();
                veneers.push((name.clone(), *start, target));
            }
            _ => {}
        }
    }
    veneers
}

/// PR ld/30590: the prefix-tree section matcher dropped the old meaning of a
/// bare archive name as an input-section file pattern (`lib1.a(*)`), so the
/// archive's members went to the later `*(.text)` statement instead.
/// Checks the members pulled from lib1.a land in `.init-text`.
#[test]
fn pr_30590_bare_archive_name_file_pattern_selects_its_members() {
    if !elf_x86_64_host() || !have(&["ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O1", "-fno-asynchronous-unwind-tables"];
    let one = cc(&t, "gcc", &flags, "t1.c", "int func3(void);\nint func1(void) { return func3(); }\n");
    let two = cc(&t, "gcc", &flags, "t2.c", "int func1(void);\nint func2(void) { return func1(); }\n");
    let three = cc(&t, "gcc", &flags, "t3.c", "int func3(void) { return 0; }\n");
    checked(Command::new("ar").arg("cr").arg(t.path("lib1.a")).args([&one, &two]));
    checked(Command::new("ar").arg("cr").arg(t.path("lib2.a")).arg(&three));
    write(
        &t,
        "linker.ld",
        "ENTRY (func2)\nSECTIONS\n{\n  . = 0x1000;\n  .init-text ALIGN(4) :\n  {\n    lib1.a(*)\n  }\n\
         \n  . = 0x100000;\n  .text ALIGN(4) :\n  {\n    *(.text)\n  }\n}\n",
    );
    let exe = t.path("out.bin");
    let mut command = gnu();
    command.current_dir(t.dir.path());
    let inputs = [Path::new("lib1.a"), Path::new("lib2.a")];
    assert_success(&link_with(command, &["-T", "linker.ld"], &inputs, &exe));
    let symbols = nm(&[], &exe);
    for name in ["func1", "func2"] {
        let address = b37_symbol(&symbols, name).expect(&symbols);
        assert!((0x1000..0x100000).contains(&address), "{name} not in .init-text:\n{symbols}");
    }
    assert!(b37_symbol(&symbols, "func3").expect(&symbols) >= 0x100000, "{symbols}");
}

/// PR ld/30697: on ppc32, a hidden TLS symbol accessed both local-dynamic
/// and global-dynamic in a shared library lost the DTPMOD32 dynamic reloc of
/// one of its tls_index pairs, so __tls_get_addr read a module id of zero.
/// Checks both GOT pairs the code addresses carry R_PPC_DTPMOD32.
#[test]
fn pr_30697_ppc32_mixed_ld_and_gd_tls_pairs_get_dtpmod() {
    if !have(&["powerpc-linux-gnu-as", "powerpc-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc-linux-gnu-as",
        &["-a32"],
        "tls.s",
        "\t.section \".tbss\",\"awT\",@nobits\n\t.global _start,x\n\t.hidden x\n\t.align 2\nx:\t.space 4\n\
         \t.text\n_start:\n addi 3,30,x@got@tlsgd\n bl __tls_get_addr(x@tlsgd)@plt\n\n\
         addi 3,30,x@got@tlsld\n bl __tls_get_addr(x@tlsld)@plt\n addis 3,3,x@dtprel@ha\n addi 3,3,x@dtprel@l\n",
    );
    let lib = t.path("tls.so");
    assert_success(&ld(&["-shared", "-melf32ppc"], &[&object], &lib));
    let got = b37_symbol(&nm(&[], &lib), "_GLOBAL_OFFSET_TABLE_").expect("_GLOBAL_OFFSET_TABLE_");
    let disassembly = tool_stdout("powerpc-linux-gnu-objdump", &["-d"], &lib);
    let pairs: Vec<u64> = disassembly
        .lines()
        .filter_map(|line| line.split("addi    r3,r30,").nth(1))
        .map(|offset| got.wrapping_add_signed(offset.trim().parse::<i64>().unwrap()))
        .collect();
    assert_eq!(pairs.len(), 2, "{disassembly}");
    let relocs = readelf_stdout(&["-rW"], &lib);
    for pair in pairs {
        assert!(
            relocs.lines().any(|line| {
                line.contains("R_PPC_DTPMOD32")
                    && line.split_whitespace().next().and_then(|v| u64::from_str_radix(v, 16).ok()) == Some(pair)
            }),
            "no DTPMOD32 for the tls_index at {pair:#x}:\n{relocs}\n{disassembly}"
        );
    }
}

/// PR ld/30811: with clang ThinLTO, ld crashed checking whether an LLVM IR
/// archive member defined a symbol that was common in the hash table (an
/// OpenMP `#pragma omp critical` lock). Checks such an archive links and runs.
#[test]
fn pr_30811_ir_archive_member_with_common_symbol() {
    if !elf_x86_64_host() || !clang_llvmgold_available() || !have(&["clang", "llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto=thin", "-fcommon", "-O1"];
    let utils = cc(&t, "clang", &flags, "utils.c", "int common_var;\nvoid utils(void) { common_var = 1; }\n");
    cc(
        &t,
        "clang",
        &flags,
        "exec.c",
        "extern int common_var;\nvoid utils(void);\nint main(void) { utils(); return common_var == 1 ? 0 : 1; }\n",
    );
    checked(Command::new("llvm-ar").arg("cr").arg(t.path("libutils.a")).arg(&utils));
    let out = driver(&t, "clang").args(["-flto=thin", "exec.o", "libutils.a", "-o", "main"]).output().unwrap();
    assert_success(&out);
    assert_eq!(run(&t.path("main")).status.code(), Some(0));
}

/// PR ld/30824: ppc64 `-z pack-relative-relocs` counted ADDR64 words on
/// 4-byte boundaries as RELR candidates, but RELR (and RELATIVE) only cover
/// 8-byte aligned words, so ld hit an internal error.
/// Checks a PIE with such words links with RELR and its pointers work.
#[test]
fn pr_30824_ppc64_relr_with_words_on_four_byte_boundaries() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "main.c",
        "extern char tab[];\nint x = 42, y = 7;\nint main(void) {\n  int *a, *b, *c;\n\
         __builtin_memcpy(&a, tab + 4, 8);\n  __builtin_memcpy(&b, tab + 12, 8);\n\
         __builtin_memcpy(&c, tab + 22, 8);\n  return *a + *b + *c == 91 ? 0 : 1;\n}\n",
    );
    write(&t, "tab.s", " .data\n .p2align 3\n .globl tab\ntab:\n .long 0\n .quad x\n .quad y\n .short 0\n .quad x\n");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc")
        .args(["-O1", "-fPIE", "-pie", "-Wl,-z,pack-relative-relocs", "main.c", "tab.s", "-o", "main"])
        .output()
        .unwrap();
    assert_success(&out);
    let exe = t.path("main");
    let dynamic = readelf_stdout(&["-dW"], &exe);
    assert!(dynamic.contains("(RELR)"), "{dynamic}");
    let ran = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(ran.status.code(), Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// PR ld/30865: a fill value written as a plain `0x` literal is a byte
/// pattern of its own length, while decimal values, `$`/`H` hex, magnitude
/// suffixes and expressions are 4-byte big-endian numbers (documented by the
/// fix). Checks every form from the upstream fill2 test.
#[test]
fn pr_30865_fill_hex_literal_and_numeric_forms() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "fill.s", " .text\n .byte 1,1,1,1\n");
    write(
        &t,
        "fill.t",
        "SECTIONS {\n  .foo :\n  {\n    . += 4;\n    FILL (144)\n    . += 4;\n    FILL (0x91)\n    . += 4;\n\
         FILL ($92)\n    . += 4;\n    FILL (93H)\n    . += 4;\n    FILL (0x94K)\n    . += 4;\n\
         FILL (0x009695)\n    . += 4;\n    FILL (0x90+0x7)\n    . += 4;\n    FILL (0x0001020304050607)\n\
         . += 8;\n    FILL ($0001020304050607)\n    . += 8;\n    FILL (0x08090a0b0c0d0e0f)\n    . += 4;\n\
         LONG(0xffffffff)\n  } =0\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let exe = t.path("fill");
    assert_success(&ld(&["-T", t.path("fill.t").to_str().unwrap()], &[&object], &exe));
    let dump = readelf_stdout(&["-x", ".foo"], &exe);
    let words: Vec<&str> = dump
        .lines()
        .filter(|line| line.trim_start().starts_with("0x"))
        .flat_map(|line| {
            line.split_whitespace()
                .skip(1)
                .take(4)
                .take_while(|word| word.len() == 8 && word.chars().all(|c| c.is_ascii_hexdigit()))
        })
        .collect();
    assert_eq!(
        words,
        [
            "00000000", "00000090", "91919191", "00000092", "00000093", "00025000", "00969500", "00000097", "00010203",
            "04050607", "04050607", "04050607", "08090a0b", "ffffffff",
        ],
        "{dump}"
    );
}

/// PR ld/30877: RISC-V placed .got after .data, outside PT_GNU_RELRO, so
/// `-z relro -z now` left the GOT (and the resolved PLT slots) writable.
/// Checks .got and .got.plt fall inside PT_GNU_RELRO with -z now, .got does
/// with lazy binding, and both programs run.
#[test]
fn pr_30877_riscv_relro_covers_the_got() {
    if !have(&["riscv64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "t.c", "#include <stdio.h>\nint main(void) { printf(\"hi %d\\n\", 1); return 0; }\n");
    for (binding, protected) in [("now", &[".got", ".got.plt"][..]), ("lazy", &[".got"][..])] {
        let exe = t.path(binding);
        let relro = format!("-Wl,-z,relro,-z,{binding}");
        let out = driver(&t, "riscv64-linux-gnu-gcc")
            .args(["-O1", "-fPIE", "-pie", &relro, "t.c", "-o"])
            .arg(&exe)
            .output()
            .unwrap();
        assert_success(&out);
        let segments = readelf_stdout(&["-lW"], &exe);
        let line = segments.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).expect(&segments);
        let fields: Vec<&str> = line.split_whitespace().collect();
        let start = u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).unwrap();
        let end = start + u64::from_str_radix(fields[5].trim_start_matches("0x"), 16).unwrap();
        let sections = readelf_stdout(&["-SW"], &exe);
        for name in protected {
            let Some(line) = sections.lines().find(|line| line.contains(&format!(" {name} "))) else {
                continue;
            };
            let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
            let address = u64::from_str_radix(fields[2], 16).unwrap();
            let size = u64::from_str_radix(fields[4], 16).unwrap();
            assert!(
                start <= address && address + size <= end,
                "{binding}: {name} at {address:#x}+{size:#x} outside RELRO {start:#x}..{end:#x}\n{sections}"
            );
        }
        if have(&["qemu-riscv64-static"]) {
            let ran = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
            assert_eq!(String::from_utf8_lossy(&ran.stdout), "hi 1\n", "{binding}");
        }
    }
}

/// PR ld/30930: an AArch64 long-branch veneer and the BTI landing-pad veneer
/// it targeted got the same stub name when the target was within reach of
/// the first veneer, so a single veneer was emitted that branched to itself
/// (mame hung at startup). Checks no veneer jumps to itself and the
/// program exits through its far, BTI-less target.
#[test]
fn pr_30930_aarch64_bti_veneer_does_not_branch_to_itself() {
    if !have(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "a.s",
        ".global _start\n.type _start, %function\n_start:\n b foo\n.zero 0x07000000\n",
    );
    let b = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "b.s",
        ".zero 0x01000000\n.global foo\n.type foo, %function\nfoo:\n mov x0, #42\n mov x8, #93\n svc #0\n",
    );
    let exe = t.path("a.out");
    assert_success(&ld(&["-m", "aarch64linux", "-z", "force-bti"], &[&a, &b], &exe));
    std::fs::remove_file(&a).unwrap();
    std::fs::remove_file(&b).unwrap();
    let disassembly = tool_stdout("aarch64-linux-gnu-objdump", &["-d", "--start-address=0x7000000"], &exe);
    let foo = b37_symbol(&nm(&[], &exe), "foo").expect("foo");
    let veneers = b37_aarch64_veneers(&disassembly);
    assert!(!veneers.is_empty(), "no long-branch veneer:\n{disassembly}");
    for (name, start, target) in &veneers {
        assert_ne!(start, target, "{name} branches to itself:\n{disassembly}");
        assert!(*target <= foo, "{name} jumps past foo:\n{disassembly}");
    }
    if have(&["qemu-aarch64-static"]) {
        let ran = Command::new("qemu-aarch64-static").arg(&exe).output().unwrap();
        assert_eq!(ran.status.code(), Some(42), "{}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// PR ld/30944: with LoongArch linker relaxation, the R_LARCH_ALIGN padding
/// behind `.balign 256` was not honoured after relaxing earlier code, so
/// 256-byte aligned function thunks (libglvnd) ended up misaligned.
/// Checks both functions are 256-byte aligned and 0x100 apart.
#[test]
fn pr_30944_loongarch_relaxation_keeps_balign() {
    if !have(&["loongarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let body = "la.global $a0,exit\nnop\n.word 0x12345678\n.word 0x0\n";
    let object = gas(
        &t,
        "loongarch64-linux-gnu-as",
        &[],
        "t.s",
        &format!(".text\n.balign 256\nfunc1:\n{body}\n.balign 256\nfunc2:\n{body}"),
    );
    let lib = t.path("t.so");
    assert_success(&ld(&["-m", "elf64loongarch", "-shared"], &[&object], &lib));
    let symbols = nm(&[], &lib);
    let func1 = b37_symbol(&symbols, "func1").expect(&symbols);
    let func2 = b37_symbol(&symbols, "func2").expect(&symbols);
    assert_eq!((func1 % 256, func2 % 256), (0, 0), "{symbols}");
    assert_eq!(func2 - func1, 0x100, "{symbols}");
}

/// PR ld/30957: the AArch64 BTI veneer optimisation looked at the branch
/// source's file instead of the target's, adding `bti c; b` veneers before
/// targets that already start with BTI.
/// Checks no BTI veneer is created and the long-branch veneers reach the
/// targets directly.
#[test]
fn pr_30957_aarch64_no_bti_veneer_for_bti_target() {
    if !have(&["aarch64-linux-gnu-as", "aarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let note = ".section .note.gnu.property,\"a\"\n.align 3\n.word 4\n.word 16\n.word 5\n.string \"GNU\"\n\
                .word 3221225472\n.word 4\n.word 1\n.align 3\n";
    let a = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "a.s",
        &format!(
            ".section .a.text,\"ax\",@progbits\n.align 2\n.global a_func\n.type a_func, %function\n\
             a_func:\n hint 34\n b b_func\n{note}"
        ),
    );
    let b = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "b.s",
        &format!(
            ".section .b.text,\"ax\",@progbits\n.align 2\n.global b_func\n.type b_func, %function\n nop\n\
             b_func:\n hint 34\n ret\n.global _start\n.type _start, %function\n_start:\n b a_func\n{note}"
        ),
    );
    let exe = t.path("a.out");
    let args = ["-m", "aarch64linux", "--section-start=.a.text=0x00040000", "--section-start=.b.text=0x08041000"];
    assert_success(&ld(&args, &[&a, &b], &exe));
    let symbols = nm(&[], &exe);
    assert!(!symbols.contains("bti_veneer"), "{symbols}");
    let disassembly = tool_stdout("aarch64-linux-gnu-objdump", &["-d"], &exe);
    let veneers = b37_aarch64_veneers(&disassembly);
    let a_func = b37_symbol(&symbols, "a_func").expect(&symbols);
    let b_func = b37_symbol(&symbols, "b_func").expect(&symbols);
    let mut targets: Vec<u64> = veneers.iter().map(|(_, _, target)| *target).collect();
    targets.sort();
    assert_eq!(targets, [a_func, b_func], "{disassembly}");
}

/// PR ld/30984: an input section literally named `*ABS*` made ld pick the
/// absolute section as the orphan's output section and fail an assertion.
/// Checks the link succeeds (also -pie) and `*ABS*` stays an ordinary
/// non-allocated section.
#[test]
fn pr_30984_section_named_abs_is_an_ordinary_orphan() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "t.s",
        ".intel_syntax noprefix\n.section .text\n.code32\n.global main\nmain:\n  mov eax, 0xDEADBEEF\n\
         push eax\n  push message\n  add esp, 8\n  ret\n.section *ABS*\nmessage: .asciz \"Register = %08X\"\n",
    );
    for flags in [&["-m", "elf_i386", "-e", "main"][..], &["-m", "elf_i386", "-pie", "-e", "main"]] {
        let exe = t.path("out");
        assert_success(&ld(flags, &[&object], &exe));
        let sections = readelf_stdout(&["-SW"], &exe);
        let line = sections.lines().find(|line| line.contains("*ABS*")).expect(&sections);
        let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
        assert_eq!(fields[1], "PROGBITS", "{flags:?}: {sections}");
        assert_eq!(fields.len(), 9, "{flags:?}: `*ABS*` should carry no flags:\n{sections}");
    }
}

/// PR ld/30875: an output section type such as `(READONLY)` was not applied
/// when the section had no input and was only kept by a `. = .` assignment,
/// so it came out writable.
/// Checks the kept empty `foo (READONLY)` section has no SHF_WRITE.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 30875): empty `foo (READONLY) : { *(bar) . = . ; }` gets SHF_WRITE"]
fn pr_30875_readonly_type_applies_to_section_kept_by_dot_assignment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: ret\n");
    write(&t, "s.t", "SECTIONS {\n  .text : { *(.text) }\n  foo (READONLY) :\n  {\n    *(bar)\n    . = . ;\n  }\n}\n");
    let exe = t.path("out");
    assert_success(&ld(&["-T", t.path("s.t").to_str().unwrap()], &[&object], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    let line = sections.lines().find(|line| line.contains(" foo ")).expect(&sections);
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    // Name Type Address Off Size ES [Flg] Lk Inf Al
    let flags = if fields.len() == 10 { fields[6] } else { "" };
    assert!(!flags.contains('W'), "READONLY section `foo` is writable:\n{sections}");
}
