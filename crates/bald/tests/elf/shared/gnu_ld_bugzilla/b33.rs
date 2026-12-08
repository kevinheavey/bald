//! Batch b33: GNU ld bugzilla PRs 27259-28124 (LINK_ORDER self-links, LTO, PE flags, code16, IFUNC GOTOFF).

use super::*;

/// `readelf -SW` reports section `name` as SHF_LINK_ORDER (`L`) with
/// `sh_link` naming the section itself.
fn b33_self_linked(sections: &str, name: &str) -> bool {
    sections.lines().any(|line| {
        let Some((head, rest)) = line.split_once(']') else { return false };
        let Ok(index) = head.trim_start().trim_start_matches('[').trim().parse::<u32>() else { return false };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        fields.first() == Some(&name)
            && fields.len() >= 9
            && fields[fields.len() - 4].contains('L')
            && fields[fields.len() - 3].parse::<u32>() == Ok(index)
    })
}

/// The value `nm` gives `symbol` in `file`.
fn b33_nm_value(file: &Path, symbol: &str) -> u64 {
    let listing = nm(&[], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("no {symbol} in:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The addresses `objdump -d` annotates as `# <hex> <symbol>`.
fn b33_annotated_targets(disassembly: &str, symbol: &str) -> Vec<u64> {
    let tag = format!(" <{symbol}>");
    disassembly
        .lines()
        .filter(|line| line.ends_with(&tag))
        .filter_map(|line| {
            let hex = line.rsplit_once(" # ")?.1.split_whitespace().next()?;
            u64::from_str_radix(hex, 16).ok()
        })
        .collect()
}

/// The (name, Characteristics) of each section header of a PE image.
fn b33_pe_sections(image: &Path) -> Vec<(String, u32)> {
    let data = std::fs::read(image).unwrap();
    let u16_at = |at: usize| u16::from_le_bytes([data[at], data[at + 1]]) as usize;
    let u32_at = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    let pe = u32_at(0x3c) as usize;
    assert_eq!(&data[pe..pe + 4], b"PE\0\0");
    let count = u16_at(pe + 6);
    let headers = pe + 24 + u16_at(pe + 20);
    (0..count)
        .map(|i| {
            let header = headers + 40 * i;
            let name = String::from_utf8_lossy(&data[header..header + 8]).trim_end_matches('\0').to_owned();
            (name, u32_at(header + 36))
        })
        .collect()
}

/// clang's LLVMgold.so, when there is one.
fn b33_llvmgold() -> Option<String> {
    if !have(&["clang"]) || !clang_llvmgold_available() {
        eprintln!("skipping: clang's LLVMgold.so is not available");
        return None;
    }
    let out = Command::new("clang").arg("-print-file-name=LLVMgold.so").output().ok()?;
    let path = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    Path::new(&path).is_file().then_some(path)
}

/// PR ld/27259: an SHF_LINK_ORDER section whose sh_link names itself sent
/// `--gc-sections` into an endless loop.
/// Checks the link finishes, keeping the live self-linked section with its
/// self-link, also for clang's `__llvm_prf_cnts` idiom under `-shared`.
#[test]
fn pr_27259_self_linked_link_order_section_under_gc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "stack.s",
        ".section .stack_sizes,\"o\",%progbits,live,unique,0\nlive:\n.byte 1\n\
         .section .stack_sizes,\"o\",%progbits,dead,unique,1\ndead:\n.byte 2\n\
         .section .text.main,\"ax\",%progbits\n.globl _start\n_start:\n.byte 0\n\
         .section .note,\"\",%note\n.dc.a live\n",
    );
    let out = t.path("stack.out");
    assert_success(&ld(&["--gc-sections", "-e", "_start"], &[&object], &out));
    let sections = readelf_stdout(&["-SW"], &out);
    assert!(b33_self_linked(&sections, ".stack_sizes"), "{sections}");
    let dump = readelf_stdout(&["-x", ".stack_sizes"], &out);
    assert!(dump.contains("0x00000000 01"), "the live entry is lost:\n{dump}");

    let profile = gas(
        &t,
        "as",
        &[],
        "prof.s",
        ".hidden __start___llvm_prf_cnts\n.hidden __stop___llvm_prf_cnts\n.globl _start\n_start:\n\
         leaq __start___llvm_prf_cnts(%rip), %rdi\nleaq __stop___llvm_prf_cnts(%rip), %rsi\n\
         .section .text.foo,\"ax\",@progbits\n.globl foo\nfoo:\nincq .L__profc_foo(%rip)\n\
         .section __llvm_prf_cnts,\"aw\",@progbits\n.section __llvm_prf_data,\"aw\",@progbits\n\
         .section __llvm_prf_cnts,\"awo\",@progbits,.L__profc_foo,unique,1\n.L__profc_foo:\n.zero 8\n\
         .section __llvm_prf_data,\"awo\",@progbits,.L__profc_foo,unique,2\n.L__profd_foo:\n\
         .quad 6699318081062747564\n.quad 0\n.quad .L__profc_foo\n.quad foo\n.quad 0\n.long 1\n.zero 4\n",
    );
    for (name, flags) in [("prof.so", &["-shared"][..]), ("prof.out", &[][..])] {
        let out = t.path(name);
        let mut args = vec!["--gc-sections", "--print-gc-sections"];
        args.extend_from_slice(flags);
        assert_success(&ld(&args, &[&profile], &out));
        let sections = readelf_stdout(&["-SW"], &out);
        assert!(b33_self_linked(&sections, "__llvm_prf_cnts"), "{name}:\n{sections}");
    }
}

/// PR ld/27311: an LTO object defining `inlib1`, linked against a library
/// whose dependency exports `inlib1@@LIBFOO`, failed with "undefined
/// reference to symbol 'inlib1@@LIBFOO'" / "DSO missing from command line".
/// Checks both the default and the hidden definition link and do not
/// export `inlib1`.
#[test]
fn pr_27311_lto_definition_with_versioned_indirect_library_symbol() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr27311.ver", "LIBFOO {\n  *;\n};\n");
    write(&t, "a.c", "void inlib1(void) {}\n");
    write(&t, "b.c", "void inlib2(void) {}\n");
    let liba = t.path("libpr27311a.so");
    let libb = t.path("libpr27311b.so");
    let mut link = driver(&t, "gcc");
    link.args(["-shared", "-fPIC", "a.c", "-Wl,--version-script=pr27311.ver", "-o"]).arg(&liba);
    assert_success(&link.output().unwrap());
    let mut link = driver(&t, "gcc");
    link.args(["-shared", "-fPIC", "b.c", "-Wl,--no-as-needed"]).arg(&liba).arg("-o").arg(&libb);
    assert_success(&link.output().unwrap());
    for (name, source) in [
        ("c.c", "void inlib1(void) {}\nint main()\n{\n  return 0;\n}\n"),
        ("d.c", "__attribute__((visibility(\"hidden\"))) void inlib1(void) {}\nint main()\n{\n  return 0;\n}\n"),
    ] {
        let object = cc(&t, "gcc", &["-flto"], name, source);
        let exe = t.path(&format!("{name}.out"));
        let mut link = driver(&t, "gcc");
        link.arg(&object).arg("-Wl,--no-as-needed,--rpath-link=.").arg(&libb).arg("-o").arg(&exe);
        assert_success(&link.output().unwrap());
        let dynsyms = readelf_stdout(&["--dyn-syms", "--wide"], &exe);
        assert!(!dynsyms.contains("inlib1"), "{name}:\n{dynsyms}");
        let result = run_with_library_path(&exe, t.dir.path());
        assert_eq!(result.status.code(), Some(0), "{name}");
    }
}

/// PR ld/27441: with `--as-needed`, an LTO object's references to `func1`
/// (weak in the first library, strong in the second) and `func2` (second
/// only) must keep both libraries DT_NEEDED, as gold did.
/// Checks both NEEDED entries survive.
#[test]
fn pr_27441_lto_as_needed_keeps_both_providers() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "int func1 (void) { return 1; }\nint func2 (void) { return 2; }\n");
    write(&t, "b.c", "int __attribute__((weak)) func1 (void) { return 3; }\n");
    let liba = t.path("libpr27441a.so");
    let libb = t.path("libpr27441b.so");
    for (source, lib) in [("a.c", &liba), ("b.c", &libb)] {
        let out = driver(&t, "gcc").args(["-shared", "-fPIC", source, "-o"]).arg(lib).output();
        assert_success(&out.unwrap());
    }
    let object = cc(
        &t,
        "gcc",
        &["-fPIC", "-flto"],
        "c.c",
        "extern int func1 (void);\nextern int func2 (void);\n\
         int\ncallthem (void)\n{\n  return func1 () + func2 ();\n}\n",
    );
    let lib = t.path("libpr27441c.so");
    let out = driver(&t, "gcc")
        .args(["-shared", "-fPIC", "-Wl,--as-needed"])
        .arg(&object)
        .arg(&libb)
        .arg(&liba)
        .arg("-o")
        .arg(&lib)
        .output();
    assert_success(&out.unwrap());
    let dynamic = readelf_stdout(&["-dW"], &lib);
    for needed in ["libpr27441b.so]", "libpr27441a.so]"] {
        assert!(dynamic.lines().any(|l| l.contains("(NEEDED)") && l.contains(needed)), "{needed}:\n{dynamic}");
    }
}

/// PR ld/27566: RISC-V lui/auipc relaxation to gp-relative forms ignored the
/// padding DATA_SEGMENT_ALIGN / RELRO alignment adds later, giving
/// "relocation truncated to fit: R_RISCV_GPREL_I".
/// Checks both reported layouts link and every reference reaches its symbol.
#[test]
fn pr_27566_riscv_gp_relaxation_across_data_segment_padding() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let first = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "a.s",
        ".option nopic\n.section .rodata\n.align 10\n.Lpadding0:\n.zero 0x10\n\
         .section .rodata\n.align 3\n.globl hello_rodata\n.set hello_rodata, . + 0x1800\n.Lpadding:\n.zero 128\n\
         .section .init_array\n.globl padding_init_array\npadding_init_array:\n.zero 0x100\n\
         .text\n.align 1\n.globl main\nmain:\nlui a5,%hi(hello_rodata)\naddi a5,a5,%lo(hello_rodata)\n",
    );
    let out = t.path("a.out");
    assert_success(&ld(&["-z", "relro", "-e", "main"], &[&first], &out));
    let disassembly = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &out);
    let targets = b33_annotated_targets(&disassembly, "hello_rodata");
    assert!(!targets.is_empty(), "{disassembly}");
    assert!(targets.iter().all(|&a| a == b33_nm_value(&out, "hello_rodata")), "{disassembly}");

    let second = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "b.s",
        ".text\n.globl hello\nhello:\n.rept 6000\nlla a0, ARCHOR0\n.endr\n\
         .section .rodata\n.set ARCHOR0, . + 4598\n.fill 100, 4, 0x12345678\n\
         .data\n.align 3\nworld:\n.rept 860\n.long 0x1000\n.endr\n",
    );
    let out = t.path("b.out");
    assert_success(&ld(&["-e", "hello"], &[&second], &out));
    let disassembly = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &out);
    let targets = b33_annotated_targets(&disassembly, "ARCHOR0");
    let archor = b33_nm_value(&out, "ARCHOR0");
    assert_eq!(targets.len(), 6000, "not every lla reaches ARCHOR0");
    assert!(targets.iter().all(|&a| a == archor), "an lla misses ARCHOR0 ({archor:#x})");
}

/// PR ld/27567: ld set IMAGE_SCN_ALIGN_* characteristics, which are only
/// valid in object files, on the sections of executables and DLLs.
/// Checks no section header of a linked EXE or DLL carries them.
#[test]
fn pr_27567_pe_image_sections_have_no_alignment_characteristics() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let mingw = "x86_64-w64-mingw32-gcc";
    cc(
        &t,
        mingw,
        &[],
        "a.c",
        "int x = 5;\nconst int y[4] = {1, 2, 3, 4};\n__attribute__((aligned(64))) char big[64] = {1};\n\
         __declspec(dllexport) int get(void) { return x + y[1] + big[0]; }\n\
         int main(void) { return get(); }\n",
    );
    for (name, flags) in [("a.exe", &[][..]), ("a.dll", &["-shared"][..])] {
        let image = t.path(name);
        assert_success(&mingw_link(&t, mingw, &[flags, &["a.o"]].concat(), &image));
        let sections = b33_pe_sections(&image);
        assert!(sections.iter().any(|(n, _)| n == ".text"), "{name}: {sections:x?}");
        for (section, characteristics) in &sections {
            assert_eq!(characteristics & 0x00f0_0000, 0, "{name} {section}: {characteristics:#x}");
        }
    }
}

/// PR ld/27587: undefined-reference diagnostics read DWARF 5 from GCC LTO,
/// whose LTRANS unit points (DW_FORM_ref_addr) at an abstract DIE in the
/// early-debug object, and failed with "DWARF error: invalid abstract
/// instance DIE ref".
/// Checks the error names `stack_size` with its source line and no DWARF error.
#[test]
fn pr_27587_dwarf5_cross_object_abstract_origin_in_undefined_diagnostic() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    cc(
        &t,
        "gcc",
        &["-O2", "-gdwarf-5", "-flto", "-w"],
        "t.c",
        "char main_prompt[1];\nint sprintf(char *, char *, ...);\nvoid stack_size();\n\
         void main() { sprintf(main_prompt, \"\", stack_size); }\n",
    );
    // -save-temps keeps GCC's LTRANS object and the early-debug object it refers to.
    let out = driver(&t, "gcc").args(["-O2", "-gdwarf-5", "-flto", "-w", "-save-temps", "t.o", "-o", "a.out"]).output();
    no_crash(&out.unwrap());
    let ltrans = t.path("a.ltrans0.ltrans.o");
    let early = t.path("t.o.debug.temp.o");
    if !ltrans.is_file() || !early.is_file() {
        eprintln!("skipping: gcc did not keep its LTRANS and early-debug objects");
        return;
    }
    let stderr = rejected(&ld(&["-e", "main"], &[&ltrans, &early], &t.path("x.out")));
    assert!(stderr.contains("t.c:4"), "{stderr}");
    assert!(stderr.contains("undefined reference to `stack_size'"), "{stderr}");
    assert!(!stderr.contains("DWARF error"), "{stderr}");
}

/// PR ld/27659: linking a clang `-flto` object for armhf through LLVMgold
/// crashed ld (bfd_elf32_swap_symbol_out with a NULL shndx).
/// Checks the link succeeds and the program runs.
#[test]
fn pr_27659_armhf_llvmgold_lto_links_and_runs() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let Some(plugin) = b33_llvmgold() else { return };
    let t = TestDir::new();
    let object = cc(
        &t,
        "clang",
        &["-target", "arm-linux-gnueabihf", "-flto", "-O2"],
        "foo.c",
        "int printf(const char *, ...);\nint main() {\nif (1==1) {\n  printf(\"true\");\n}else{\n  \
         printf(\"false\");\n  return 42;\n}\nreturn 0;}\n",
    );
    let exe = t.path("foo");
    let mut link = driver(&t, "arm-linux-gnueabihf-gcc");
    link.arg(&object).arg(format!("-Wl,-plugin,{plugin}")).arg("-o").arg(&exe);
    assert_success(&link.output().unwrap());
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "true");
    assert_eq!(result.status.code(), Some(0));
}

/// PR ld/27755: ppc32 `-mlongcall` code (inline PLT sequences, R_PPC_PLTCALL)
/// sent ppc_elf_inline_plt into an endless loop.
/// Checks dynamic and static `-mlongcall` programs link and run.
#[test]
fn pr_27755_ppc32_longcall_inline_plt_links_and_runs() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    let source = "#include <stdio.h>\nstatic int f(int x) { return x * 3; }\nint (*volatile p)(int) = f;\n\
                  int main(void) { printf(\"lc=%d\\n\", p(14)); return 0; }\n";
    let object = cc(&t, "powerpc-linux-gnu-gcc", &["-mlongcall", "-O2"], "t.c", source);
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains("R_PPC_PLTCALL"), "no inline PLT call to exercise:\n{relocs}");
    for (name, flags) in [("t", &[][..]), ("t-static", &["-static"][..])] {
        let exe = t.path(name);
        let out = driver(&t, "powerpc-linux-gnu-gcc").args(flags).arg(&object).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let result = qemu_run("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "lc=42\n", "{name}");
    }
}

/// PR ld/27905: a `.code16gcc` jump in an ELF32 container is a 16-bit
/// PC-relative branch that wraps within the 64 KiB segment; ld reported
/// "relocation truncated to fit: R_386_PC16".
/// Checks the link succeeds and the jump wraps around to its target.
#[test]
fn pr_27905_code16_pc16_jump_wraps_within_segment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "rom.s",
        "\t.code16gcc\n\t.text\n\t.section .text.default_process_op.isra.0,\"ax\",@progbits\n\
         \t.type default_process_op.isra.0, @function\ndefault_process_op.isra.0:\n\tret\n\
         \t.section .text.mpt_scsi_process_op,\"ax\",@progbits\n\t.type mpt_scsi_process_op, @function\n\
         mpt_scsi_process_op:\n\tjmp default_process_op.isra.0\n",
    );
    write(
        &t,
        "rom.lds",
        "OUTPUT_FORMAT(\"elf32-i386\")\nOUTPUT_ARCH(\"i386\")\nSECTIONS\n{\n\
         .text.default_process_op.isra.0 0x737c : { *(.text.default_process_op.isra.0) }\n\
         .text.mpt_scsi_process_op 0xf869 : { *(.text.mpt_scsi_process_op) }\n}\n",
    );
    let out = t.path("rom");
    assert_success(&ld(&["-m", "elf_i386", "-T", t.path("rom.lds").to_str().unwrap()], &[&object], &out));
    // 0x737c - (0xf869 + 3) wraps to 0x7b10 in 16 bits.
    let dump = objdump(&["-s", "-j", ".text.mpt_scsi_process_op"], &out);
    assert!(dump.contains(" f869 e9107b"), "{dump}");
}

/// PR ld/27952: an ET_DYN DF_1_PIE executable given as a link input was
/// accepted as a shared library (glibc refuses to load it).
/// Checks linking against a PIE fails with a clean diagnostic.
#[test]
fn pr_27952_pie_is_refused_as_link_input() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "p.c", "int f(void) { return 1; }\nint main(void) { return 0; }\n");
    let pie = t.path("p");
    assert_success(&driver(&t, "gcc").args(["-fpie", "-pie", "p.c", "-o"]).arg(&pie).output().unwrap());
    let flags = readelf_stdout(&["-d"], &pie);
    assert!(flags.contains("FLAGS_1") && flags.contains("PIE"), "{flags}");
    let object = cc(&t, "gcc", &["-fPIC"], "u.c", "extern int f(void);\nint g(void) { return f(); }\n");
    let stderr = rejected(&ld(&["-shared"], &[&object, &pie], &t.path("u.so")));
    assert!(stderr.contains("executable"), "{stderr}");
}

/// PR ld/27998: i386 `foo@GOTOFF` against a local (hidden) IFUNC in an
/// executable was refused; it must resolve to the IFUNC's PLT entry with an
/// R_386_IRELATIVE, while a shared object must still refuse it.
/// Checks both.
#[test]
fn pr_27998_i386_gotoff_against_local_ifunc() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let body = ".text\n.p2align 4\n.type my_foo, @function\nmy_foo:\nret\n.size my_foo, .-my_foo\n\
                .p2align 4\n.type resolve_foo, @function\nresolve_foo:\nleal my_foo@GOTOFF(%eax), %eax\nret\n\
                .size resolve_foo, .-resolve_foo\n";
    let tail = ".type foo, @gnu_indirect_function\n.set foo,resolve_foo\n.p2align 4\n.globl bar\n\
                .type bar, @function\nbar:\nleal foo@GOTOFF(%eax), %eax\nret\n";
    let exe_object = gas(&t, "as", &["--32"], "a.s", &format!("{body}.globl foo\n.hidden foo\n{tail}"));
    let exe = t.path("a.out");
    assert_success(&ld(&["-e", "bar", "-melf_i386"], &[&exe_object], &exe));
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(relocs.contains("R_386_IRELATIVE"), "{relocs}");
    // bar's `lea disp(%eax)` with %eax = GOT must land on a PLT jump.
    let disassembly = objdump(&["-d"], &exe);
    let lea = disassembly
        .lines()
        .skip_while(|line| !line.ends_with("<bar>:"))
        .find(|line| line.contains("lea "))
        .unwrap_or_else(|| panic!("{disassembly}"));
    let operand = lea.rsplit_once("lea ").unwrap().1.trim();
    let disp = operand.split('(').next().unwrap();
    let disp = match disp.strip_prefix('-') {
        Some(hex) => -i64::from_str_radix(hex.trim_start_matches("0x"), 16).unwrap(),
        None => i64::from_str_radix(disp.trim_start_matches("0x"), 16).unwrap(),
    };
    let target = (b33_nm_value(&exe, "_GLOBAL_OFFSET_TABLE_") as i64 + disp) as u64;
    let at = format!("{target:x}:");
    let entry = disassembly.lines().find(|line| line.trim_start().starts_with(&at));
    assert!(entry.is_some_and(|line| line.contains("jmp")), "{target:#x} is not a PLT entry:\n{disassembly}");

    let lib_object = gas(&t, "as", &["--32"], "b.s", &format!("{body}{tail}"));
    let stderr = rejected(&ld(&["-shared", "-melf_i386"], &[&lib_object], &t.path("b.so")));
    assert!(stderr.contains("R_386_GOTOFF") && stderr.contains("STT_GNU_IFUNC"), "{stderr}");
}

/// PR ld/28040: with LLVMgold, ld kept a file descriptor open per claimed
/// archive member, so big LTO archives (libLLVM.so) failed with "Too many
/// open files"; the fix reuses the archive's descriptor.
/// Checks an archive of 48 bitcode members links under a 32-descriptor limit.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 28040): LLVMgold: one fd per claimed archive member; 48 members under ulimit -n 32 -> Too many open files"]
fn pr_28040_llvmgold_archive_members_share_a_descriptor() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let Some(plugin) = b33_llvmgold() else { return };
    let t = TestDir::new();
    let members = 48;
    let mut sources = Vec::new();
    let mut main = String::from("int printf(const char *, ...);\n");
    for i in 1..=members {
        write(&t, &format!("m{i}.c"), &format!("int f{i}(void) {{ return {i}; }}\n"));
        sources.push(format!("m{i}.c"));
        main.push_str(&format!("int f{i}(void);\n"));
    }
    main.push_str("int main(void) {\n  int s = 0;\n");
    for i in 1..=members {
        main.push_str(&format!("  s += f{i}();\n"));
    }
    main.push_str("  printf(\"%d\\n\", s);\n  return 0;\n}\n");
    checked(Command::new("clang").args(["-O2", "-flto", "-c"]).args(&sources).current_dir(t.dir.path()));
    let objects: Vec<String> = (1..=members).map(|i| format!("m{i}.o")).collect();
    checked(Command::new("ar").arg("rcs").arg("lib.a").args(&objects).current_dir(t.dir.path()));
    let main_object = cc(&t, "clang", &["-O2", "-flto"], "main.c", &main);
    let exe = t.path("a.out");
    let mut link = driver(&t, "gcc");
    link.arg(&main_object).arg("lib.a").arg(format!("-Wl,-plugin,{plugin}")).arg("-o").arg(&exe);
    let out = Command::new("sh")
        .arg("-c")
        .arg("ulimit -n 32 && exec \"$@\"")
        .arg("sh")
        .arg(link.get_program())
        .args(link.get_args())
        .current_dir(t.dir.path())
        .output()
        .unwrap();
    assert_success(&out);
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "1176\n");
}
