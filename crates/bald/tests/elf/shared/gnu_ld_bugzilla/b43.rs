//! Batch b43: GNU ld bugzilla PRs 33499-33864 (versioning, scripts, plugins, SFrame and scale cases).

use super::*;

/// Address of `symbol` according to `nm`.
fn b43_nm_address(file: &Path, symbol: &str) -> u64 {
    let listing = nm(&[], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("{symbol} not in nm output:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

fn b43_hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap()
}

/// PR ld/33524: `ld --oformat=binary` refused AArch64 links ("can not make
/// object file: invalid operation") although x86-64 worked.
/// Checks that the raw image starts with `_start` and its `bl main` reaches `main`.
#[test]
fn pr_33524_aarch64_oformat_binary() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let start = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "start.s",
        ".section .text.start,\"ax\",@progbits\n.global _start\n_start:\n mov x29, xzr\n mov x0, sp\n bl main\n \
         mov x8, 93\n svc #0\n",
    );
    let main = gas(&t, "aarch64-linux-gnu-as", &[], "main.s", ".text\n.globl main\nmain:\n mov w0, #42\n ret\n");
    let script = t.path("link.ld");
    std::fs::write(
        &script,
        "SECTIONS\n{\n . = 0x0;\n .text : { *(.text.start) *(.text) }\n .data : { *(.data) }\n .bss : { *(.bss) }\n}\n",
    )
    .unwrap();
    let out = t.path("out.bin");
    let link = ld(&["-m", "aarch64linux", "-T", script.to_str().unwrap(), "--oformat=binary"], &[&start, &main], &out);
    assert_success(&link);
    let image = std::fs::read(&out).unwrap();
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    assert_ne!(&image[..4], b"\x7fELF", "raw output, not ELF");
    assert_eq!(word(0), 0xaa1f03fd, "_start's `mov x29, xzr` is the first word");
    let bl = word(8);
    assert_eq!(bl >> 26, 0b100101, "`bl main` at offset 8: {bl:#x}");
    let target = 8 + (bl & 0x03ff_ffff) as usize * 4;
    assert_eq!(word(target), 0x52800540, "bl reaches `mov w0, #42` (main)");
}

/// PR ld/33530: `--gc-sections` was quadratic on an input with 20K sections
/// that reference each other in a chain.
/// Checks that the chain is kept, an unreferenced section dropped, and the program runs.
#[test]
fn pr_33530_gc_sections_long_section_chain() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let mut source = String::from(".section .text.0,\"ax\",@progbits\n.globl f_0\nf_0: ret\n");
    for i in 1..20000 {
        source.push_str(&format!(".section .text.{i},\"ax\",@progbits\n.globl f_{i}\nf_{i}: call f_{}\nret\n", i - 1));
    }
    source.push_str(".section .text.dead,\"ax\",@progbits\n.globl dead\ndead: call f_19999\nret\n");
    source.push_str(".text\n.globl _start\n_start: call f_19999\nmov $60, %eax\nxor %edi, %edi\nsyscall\n");
    let obj = gas(&t, "as", &[], "chain.s", &source);
    let exe = t.path("chain");
    let start = std::time::Instant::now();
    assert_success(&ld(&["--gc-sections"], &[&obj], &exe));
    assert!(start.elapsed() < std::time::Duration::from_secs(60), "took {:?}", start.elapsed());
    let symbols = nm(&[], &exe);
    assert!(symbols.lines().any(|line| line.ends_with(" f_0")), "the chain's end is kept");
    assert!(!symbols.lines().any(|line| line.ends_with(" dead")), "an unreferenced section is collected");
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/33565: after RISC-V relaxation shrank earlier code, a "relocation
/// truncated" error blamed the wrong function (`_label1`, not `_label2`).
/// Checks that the out-of-range JAL is rejected without blaming `_label1`.
#[test]
fn pr_33565_riscv_relax_error_names_original_location() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "err.s",
        ".text\n.global _start\n.type _start, @function\n_start:\n.option norelax\nla gp, __global_pointer$\n\
         .option relax\ncall _label2\n_label1:\nnop\n_label2:\njal 0x40000000\n",
    );
    let out = ld(&["-m", "elf64lriscv", "--relax"], &[&obj], &t.path("err"));
    let stderr = rejected(&out);
    assert!(!stderr.contains("_label1"), "the error is in _label2, not _label1:\n{stderr}");
}

/// PR ld/33633: `--build-id` ignored `.symtab`/`.strtab`, so outputs that
/// differ only in symbol names got the same build ID.
/// Checks that the build IDs differ.
#[test]
fn pr_33633_build_id_covers_symbol_names() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n.globl foo\n_start:\nfoo:\n ret\n");
    let b = gas(&t, "as", &[], "b.s", ".text\n.globl _start\n.globl bar\n_start:\nbar:\n ret\n");
    for style in ["--build-id", "--build-id=md5"] {
        let ids: Vec<String> = [(&a, "a.out"), (&b, "b.out")]
            .iter()
            .map(|(obj, name)| {
                let exe = t.path(name);
                assert_success(&ld(&[style], &[obj.as_path()], &exe));
                let notes = readelf_stdout(&["-n"], &exe);
                notes.lines().find(|line| line.contains("Build ID:")).expect("a build ID note").trim().to_string()
            })
            .collect();
        assert_ne!(ids[0], ids[1], "{style}: outputs differing in symbol names share a build ID");
    }
}

/// PR ld/33676: ld crashed when a `-b binary` input (via `TARGET(binary)`
/// and `INPUT`) was placed in a NOLOAD output section.
/// Checks that the link succeeds with a NOBITS section sized to the file.
#[test]
fn pr_33676_binary_input_in_noload_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let main = gas(&t, "as", &[], "main.s", ".text\n.globl main\nmain: xor %eax, %eax\n ret\n");
    std::fs::write(t.path("test.bin"), "DUMMY_BINARY_DATA\n").unwrap();
    std::fs::write(
        t.path("linker.ld"),
        "MEMORY\n{\n FLASH (rx) : ORIGIN = 0x60000000, LENGTH = 16M\n RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 1M\n}\n\
         ENTRY(main)\nTARGET(binary)\nINPUT(test.bin)\nOUTPUT_FORMAT(default)\nSECTIONS\n{\n\
         .text : { *(.text*) } > FLASH\n\
         .data_noload (NOLOAD) : {\n __binary_start = .;\n test.bin\n __binary_end = .;\n } > FLASH\n\
         .data : { *(.data*) } > RAM AT> FLASH\n .bss : { *(.bss*) } > RAM\n}\n",
    )
    .unwrap();
    let mut command = gnu();
    command.current_dir(t.dir.path());
    let exe = t.path("test.elf");
    assert_success(&link_with(command, &["-T", "linker.ld"], &[&main], &exe));
    let sections = readelf_stdout(&["-SW"], &exe);
    let row = sections.lines().find(|line| line.contains(" .data_noload ")).expect(".data_noload is output");
    assert!(row.contains("NOBITS"), "{row}");
    let size = b43_nm_address(&exe, "__binary_end") - b43_nm_address(&exe, "__binary_start");
    assert_eq!(size, 18, "the 18-byte binary input is in the section");
}

/// PR ld/33722: AArch64 ld put STT_SECTION symbols (`.init`, `.data`) into
/// `.dynsym` of a shared object for no reason.
/// Checks that `.dynsym` has no section symbols.
#[test]
fn pr_33722_aarch64_no_section_symbols_in_dynsym() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    // A reduced crti.o: `.init` calls into `.text` through a section-relative
    // R_AARCH64_CALL26 and `.text` takes the GOT address of a weak symbol.
    let obj = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "crti.s",
        ".text\ncall_weak_fn:\n adrp x0, :got:__gmon_start__\n ldr x0, [x0, :got_lo12:__gmon_start__]\n \
         cbz x0, 1f\n b __gmon_start__\n1: ret\n.weak __gmon_start__\n\
         .section .init,\"ax\",%progbits\n.globl _init\n.type _init, %function\n_init:\n bl call_weak_fn\n ret\n\
         .data\n.globl i\ni: .word 0\n",
    );
    let lib = t.path("t.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared"], &[&obj], &lib));
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(!dynsyms.contains(" SECTION "), "{dynsyms}");
    assert!(dynsyms.contains(" _init"), "{dynsyms}");
}

/// PR ld/33726: symbols of an output section removed for being empty
/// (`.noinit` with only symbol assignments) were attached to an unrelated
/// section in another memory region (`.tdata`).
/// Checks that `_noinit_start` keeps its RAM address and is not a TLS symbol.
#[test]
fn pr_33726_symbols_of_removed_empty_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "bug.s",
        ".text\n.global _start\n.type _start, @function\n_start:\n ret\n.size _start, . - _start\n",
    );
    let script = t.path("test.ld");
    std::fs::write(
        &script,
        "MEMORY\n{\n TLS (r): ORIGIN = 0, LENGTH = 64K\n ROM (r): ORIGIN = 0x10000000, LENGTH = 64K\n\
         RAM : ORIGIN = 0x20000000, LENGTH = 64K\n}\nENTRY(_start)\nSECTIONS\n{\n\
         .text : { *(.text .text.*) } > ROM\n\
         .data : { __idata_start = .; *(.data .data.*) . = ALIGN(4); __idata_end = .; } >RAM\n\
         .bss (NOLOAD) : { __bss_start = .; *(.bss .bss.*) . = ALIGN(4); __bss_end = .; } >RAM\n\
         .noinit (NOLOAD) : { _noinit_start = .; *(.noinit .noinit.*) _noinit_end = .; } >RAM\n\
         .tdata : { *(.tdata .tdata.*) . = ALIGN(4); __tls_tdata_size = .; } >TLS\n}\n",
    )
    .unwrap();
    let exe = t.path("bug.elf");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&obj], &exe));
    let table = objdump(&["-t"], &exe);
    for symbol in ["_noinit_start", "_noinit_end"] {
        let line = table
            .lines()
            .find(|line| line.split_whitespace().last() == Some(symbol))
            .unwrap_or_else(|| panic!("{symbol} missing:\n{table}"));
        assert!(!line.contains(".tdata"), "{symbol} is not in the TLS region's section: {line}");
        assert_eq!(b43_hex(line.split_whitespace().next().unwrap()), 0x2000_0000, "{line}");
    }
}

/// PR ld/33765: `-pie -z pack-relative-relocs` took many minutes on inputs
/// with very many sections (the symbol table was reloaded per section).
/// Checks that 20K pointer sections pack into RELR quickly and run correctly.
#[test]
fn pr_33765_pack_relative_relocs_many_sections() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    const N: usize = 20000;
    let mut source = String::new();
    for i in 0..N {
        source.push_str(&format!(
            ".section .text.f{i},\"ax\",@progbits\nf{i}: mov ${i}, %eax\n ret\n\
             .section .data.rel.ro.p{i},\"aw\",@progbits\n.p2align 3\np{i}: .quad f{i}\n"
        ));
    }
    source.push_str(".section .data.rel.ro,\"aw\",@progbits\n.p2align 3\n.globl table\ntable:\n");
    for i in 0..N {
        source.push_str(&format!(".quad p{i}\n"));
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    let table = gas(&t, "as", &[], "table.s", &source);
    let main = cc(
        &t,
        "gcc",
        &["-fPIE", "-O2"],
        "main.c",
        &format!(
            "extern int (**table[])(void);\nint main(void) {{ long s = 0; for (int i = 0; i < {N}; i++) \
             s += (*table[i])(); return s == (long){N} * ({N} - 1) / 2 ? 0 : 1; }}\n"
        ),
    );
    let exe = t.path("relr");
    let start = std::time::Instant::now();
    let mut link = driver(&t, "gcc");
    link.args(["-pie", "-Wl,-z,pack-relative-relocs"]).arg(&main).arg(&table).arg("-o").arg(&exe);
    assert_success(&link.output().unwrap());
    assert!(start.elapsed() < std::time::Duration::from_secs(60), "took {:?}", start.elapsed());
    assert!(readelf_stdout(&["-SW"], &exe).contains(".relr.dyn"), "relative relocations are packed");
    assert_eq!(run(&exe).status.code(), Some(0), "every function pointer is relocated");
}

/// PR ld/33773: RISC-V relaxation crashed ld on bare-metal startup code kept
/// in flag-less `.init.*` sections that a script places in `.text`.
/// Checks that the link succeeds and calls, jumps and `la` values resolve.
#[test]
fn pr_33773_riscv_relax_code_in_flagless_sections() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "riscv64-linux-gnu-as",
        &["-march=rv64i_zicsr"],
        "startup.s",
        ".globl rvx_boot\n.section \".init.rvx_boot\"\n.option norvc\nrvx_boot:\n la gp, __global_pointer$\n \
         la sp, __stack_top\n la t0, __bss_start\n la t1, __bss_end\n1: bgeu t0, t1, 2f\n sw zero, 0(t0)\n \
         addi t0, t0, 4\n j 1b\n2: la t0, rvx_trap_vector\n csrw mtvec, t0\n call main\n j .\n\
         .section \".init.rvx_trap_vector\"\n.globl rvx_trap_vector\nrvx_trap_vector:\n j default_trap_handler\n \
         j .\n j msi_irq_handler\n.weak default_trap_handler\ndefault_trap_handler:\n mret\n\
         .weak msi_irq_handler\n.set msi_irq_handler, default_trap_handler\n\
         .section .text.main,\"ax\",@progbits\n.globl main\nmain:\n ret\n",
    );
    let script = t.path("rvx.ld");
    std::fs::write(
        &script,
        "ENTRY(rvx_boot)\nMEMORY { RVX_TCM (wx) : ORIGIN = 0x00000000, LENGTH = 32K }\nSECTIONS\n{\n\
         .text : { *(.init.rvx_boot) *(.init.rvx_trap_vector) *(.text*) } > RVX_TCM\n\
         .data : ALIGN(4) { *(.data*) . = ALIGN(8); PROVIDE(__global_pointer$ = . + 0x800); *(.sdata*) } > RVX_TCM\n\
         .bss (NOLOAD) : ALIGN(4) { PROVIDE(__bss_start = .); *(.sbss*) *(.bss*) PROVIDE(__bss_end = .); } \
         > RVX_TCM\n/DISCARD/ : { *(.riscv.attributes) }\n}\n\
         PROVIDE(__stack_top = ORIGIN(RVX_TCM) + LENGTH(RVX_TCM));\n",
    )
    .unwrap();
    let exe = t.path("rvx.elf");
    let out = ld(&["-m", "elf64lriscv", "-T", script.to_str().unwrap(), "--gc-sections"], &[&obj], &exe);
    assert_success(&out);
    assert_eq!(b43_nm_address(&exe, "__stack_top"), 0x8000);
    let disassembly = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &exe);
    assert!(
        disassembly.lines().any(|line| line.contains("jal") && line.contains("<main>")),
        "`call main` reaches main:\n{disassembly}"
    );
    let handler_jumps =
        disassembly.lines().filter(|line| line.contains("\tj\t") && line.contains("<default_trap_handler>")).count();
    assert_eq!(handler_jumps, 2, "both vector jumps reach the handler:\n{disassembly}");
    assert!(disassembly.contains("# 8000 <__stack_top>"), "`la sp, __stack_top` loads 0x8000:\n{disassembly}");
}

/// PR ld/33830: ld created `.sframe` for the PLT even when no input had
/// SFrame data, so `--orphan-handling=error` with a script that does not
/// name `.sframe` failed ("unplaced orphan section `.sframe'").
/// Checks that such a link succeeds and writes no `.sframe`.
#[test]
fn pr_33830_no_linker_created_sframe_without_inputs() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj =
        gas(&t, "as", &[], "a.s", ".text\n.globl f\nf: call ext@PLT\n ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let script = t.path("s.ld");
    std::fs::write(
        &script,
        "SECTIONS {\n .hash : { *(.hash) } .gnu.hash : { *(.gnu.hash) } .dynsym : { *(.dynsym) } \
         .dynstr : { *(.dynstr) }\n .rela.dyn : { *(.rela.*) }\n .text : { *(.text*) *(.plt) *(.plt.*) *(.iplt) }\n\
         .eh_frame : { *(.eh_frame) }\n .dynamic : { *(.dynamic) }\n .got : { *(.got) *(.got.plt) *(.igot*) }\n\
         .data : { *(.data*) }\n .bss : { *(.bss*) *(.dynbss) }\n\
         /DISCARD/ : { *(.note.*) *(.comment) *(.gnu.version*) *(.interp) }\n}\n",
    )
    .unwrap();
    for extra in [None, Some("--no-ld-generated-unwind-info")] {
        let lib = t.path("a.so");
        let mut args = vec!["-shared", "--orphan-handling=error", "-T", script.to_str().unwrap()];
        args.extend(extra);
        assert_success(&ld(&args, &[&obj], &lib));
        let sections = readelf_stdout(&["-SW"], &lib);
        assert!(!sections.contains(".sframe"), "{extra:?}: no input has SFrame data:\n{sections}");
    }
}

/// PR ld/33851: `.note.GNU-stack` sections of type NOTE in one object and
/// PROGBITS in another were "conflicting sections" (glibc's crt1.o).
/// Checks that `-r` merges them and the final link keeps a non-executable stack.
#[test]
fn pr_33851_mixed_note_gnu_stack_types() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".text\n.globl _start\n_start: call f\n mov $60, %eax\n xor %edi, %edi\n syscall\n\
         .section .note.GNU-stack,\"\",@note\n",
    );
    let b = gas(&t, "as", &[], "b.s", ".text\n.globl f\nf: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let partial = t.path("r.o");
    assert_success(&ld(&["-r"], &[&a, &b], &partial));
    let sections = readelf_stdout(&["-SW"], &partial);
    assert_eq!(sections.matches(".note.GNU-stack").count(), 1, "{sections}");
    for (inputs, name) in [(vec![&partial], "from-r"), (vec![&a, &b], "direct")] {
        let exe = t.path(name);
        let inputs: Vec<&Path> = inputs.iter().map(|p| p.as_path()).collect();
        assert_success(&ld(&[], &inputs, &exe));
        let headers = readelf_stdout(&["-lW"], &exe);
        let stack = headers.lines().find(|line| line.contains("GNU_STACK")).expect("a GNU_STACK header");
        assert!(stack.contains("RW ") && !stack.contains("RWE"), "{name}: {stack}");
        assert_eq!(run(&exe).status.code(), Some(0));
    }
}

/// PR ld/33863: `-z x86-64-baseline` hit an internal error (abort in
/// `_bfd_x86_elf_merge_gnu_properties`) when inputs carry ISA-needed notes.
/// Checks that the link succeeds and the note keeps baseline and v2.
#[test]
fn pr_33863_x86_64_baseline_with_isa_needed_inputs() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let note = |bits: u32| {
        format!(
            ".section .note.gnu.property,\"a\",@note\n.p2align 3\n.long 4, 16, 5\n.string \"GNU\"\n\
             .long 0xc0008002, 4, {bits}\n.p2align 3\n"
        )
    };
    let a = gas(&t, "as", &[], "n1.s", &format!("{}.text\n.globl _start\n_start: ret\n", note(1)));
    let b = gas(&t, "as", &[], "n2.s", &format!("{}.text\n.globl s2\ns2: ret\n", note(2)));
    let exe = t.path("out");
    assert_success(&ld(&["-z", "x86-64-baseline"], &[&a, &b], &exe));
    let notes = readelf_stdout(&["-n"], &exe);
    let isa = notes.lines().find(|line| line.contains("x86 ISA needed")).expect("an ISA needed property");
    assert!(isa.contains("x86-64-baseline") && isa.contains("x86-64-v2"), "{isa}");
    assert!(!isa.contains("x86-64-v3"), "{isa}");
}

/// PR ld/33577: undefined, unversioned symbols of a versioned shared object
/// (`show_undef_weak`) were bound to the Base version in `.gnu.version`.
/// Checks that the reference gets version index 0 (local, GNU ld 2.46) or 1
/// (global, unversioned, as LLD and GNU ld after PR 26002 write it), and the
/// definition its node.
#[test]
fn pr_33577_undefined_symbol_not_bound_to_base_version() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = cc(
        &t,
        "gcc",
        &["-fPIC", "-O2"],
        "vers33.c",
        "extern void show_undef_weak (void) __attribute__((weak));\n\
         void foo (void) { if (show_undef_weak) show_undef_weak (); }\n",
    );
    let map = t.path("vers33.map");
    std::fs::write(&map, "VERS_1 {\n  global:\n    foo;\n  local:\n    *;\n};\n").unwrap();
    let lib = t.path("vers33.so");
    assert_success(&ld(&["-shared", "--version-script", map.to_str().unwrap()], &[&obj], &lib));
    let versym = b43_section_bytes(&lib, ".gnu.version");
    let version = |symbol: &str| {
        let index = b43_dynsym_index(&lib, symbol);
        u16::from_le_bytes([versym[2 * index], versym[2 * index + 1]]) & 0x7fff
    };
    let undefined = version("show_undef_weak");
    assert!(undefined <= 1, "an undefined reference is not bound to a defined version node: {undefined}");
    assert_eq!(version("foo"), 2, "foo is in VERS_1");
}

/// PR ld/33720: with PHDRS and an orphan `.note.gnu.property`, the orphan
/// went to the last-named segment and a RW LOAD overlapped the text segment,
/// so the program crashed at startup.
/// Checks that LOAD segments do not overlap and the program runs.
#[test]
fn pr_33720_orphan_note_does_not_overlap_load_segments() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "m.s",
        ".text\n.globl _start\n_start:\n movq r_debug_slot(%rip), %rax\n leaq msg(%rip), %rdi\n mov $60, %eax\n \
         xor %edi, %edi\n syscall\n.section .rodata\nmsg: .string \"hello\"\n\
         .section .r_debug,\"aw\",@progbits\nr_debug_slot: .quad 0\n.bss\n.zero 4104\n\
         .section .note.gnu.property,\"a\",@note\n.p2align 3\n.long 4, 16, 5\n.string \"GNU\"\n\
         .long 0xc0000002, 4, 3\n.p2align 3\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = t.path("s.x");
    std::fs::write(
        &script,
        "ENTRY(_start)\nPHDRS {\n text PT_LOAD FILEHDR PHDRS;\n data PT_LOAD;\n r_debug PT_LOAD;\n note PT_NOTE;\n}\n\
         SECTIONS {\n . = 0x10000 + SIZEOF_HEADERS;\n\
         .note.gnu.build-id : { *(.note.gnu.build-id) } :text :note\n\
         .text : { *(.text*) } :text\n .rodata : { *(.rodata*) *(.eh_frame*) }\n\
         . = ALIGN(CONSTANT(MAXPAGESIZE));\n .data : { *(.data*) } :data\n .bss : { *(.bss*) }\n\
         . = ALIGN(CONSTANT(COMMONPAGESIZE));\n .r_debug : { *(.r_debug) } :r_debug\n}\n",
    )
    .unwrap();
    let exe = t.path("boot");
    let out = ld(&["-T", script.to_str().unwrap(), "--build-id"], &[&obj], &exe);
    if !out.status.success() {
        // Refusing the layout is acceptable; writing a broken one is not.
        rejected(&out);
        return;
    }
    let headers = readelf_stdout(&["-lW"], &exe);
    let loads: Vec<(u64, u64)> = headers
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD"))
        .map(|line| {
            let cols: Vec<&str> = line.split_whitespace().collect();
            (b43_hex(cols[2]), b43_hex(cols[2]) + b43_hex(cols[5]))
        })
        .filter(|(start, end)| end > start)
        .collect();
    for (i, a) in loads.iter().enumerate() {
        for b in &loads[i + 1..] {
            assert!(a.1 <= b.0 || b.1 <= a.0, "LOAD segments {a:x?} and {b:x?} overlap:\n{headers}");
        }
    }
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/33764: a plugin that claims a file and adds a linker script with
/// `add_input_file` made ld loop forever on a corrupted statement list.
///
/// Bald drives only compiler LTO plugins (GCC's liblto_plugin, LLVMgold), and
/// loads a plugin only to compile LTO IR, so it cannot apply this plugin's
/// script (a deliberate difference, clanker-docs/compatibility.md). Checks
/// that the plugin is never ignored silently: without IR, in either
/// personality, the link warns that its hooks do not run; with IR, where the
/// hooks run, adding a linker script fails the link with a clear error. An
/// ordinary gcc link, which passes liblto_plugin without IR, stays quiet.
#[test]
fn pr_33764_plugin_added_linker_script() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let plugin_src = t.path("plugin.c");
    std::fs::write(
        &plugin_src,
        r#"#include <string.h>
#include <sys/types.h>
struct input_file { const char *name; int fd; off_t offset; off_t filesize; void *handle; };
typedef int (*claim_fn)(const struct input_file *, int *);
typedef int (*all_read_fn)(void);
struct tv { int tag; union { int val; const char *s; void *p; } u; };
static int (*add_input_file)(const char *);
static int claim(const struct input_file *file, int *claimed) {
  const char *base = strrchr(file->name, '/');
  base = base ? base + 1 : file->name;
  *claimed = strcmp(base, "captured.in") == 0 || strcmp(base, "ir.o") == 0;
  return 0;
}
static int all_read(void) { return add_input_file("inserted.ld"); }
int onload(struct tv *tv) {
  int (*reg_claim)(claim_fn) = 0;
  int (*reg_all)(all_read_fn) = 0;
  for (; tv->tag != 0; tv++) {
    if (tv->tag == 5) reg_claim = (int (*)(claim_fn))tv->u.p;   /* LDPT_REGISTER_CLAIM_FILE_HOOK */
    if (tv->tag == 6) reg_all = (int (*)(all_read_fn))tv->u.p;  /* LDPT_REGISTER_ALL_SYMBOLS_READ_HOOK */
    if (tv->tag == 10) add_input_file = (int (*)(const char *))tv->u.p; /* LDPT_ADD_INPUT_FILE */
  }
  if (!reg_claim || !reg_all || !add_input_file) return 3;
  reg_claim(claim);
  reg_all(all_read);
  return 0;
}
"#,
    )
    .unwrap();
    let plugin = t.path("plugin.so");
    checked(Command::new("gcc").args(["-shared", "-fPIC", "-O"]).arg(&plugin_src).arg("-o").arg(&plugin));
    std::fs::write(t.path("captured.in"), "").unwrap();
    std::fs::write(t.path("inserted.ld"), "ENTRY(alt)\n").unwrap();
    // GNU ld needs two shared libraries in the link to loop.
    for name in ["h", "z"] {
        let obj = gas(&t, "as", &[], &format!("{name}.s"), &format!(".text\n.globl {name}\n{name}: ret\n"));
        assert_success(&ld(&["-shared"], &[&obj], &t.path(&format!("lib{name}.so"))));
    }
    let main = gas(&t, "as", &[], "m.s", ".text\n.globl main\nmain: call h@PLT\n ret\n.globl alt\nalt: ret\n");
    let exe = t.path("main");
    let unloaded = format!("plugin {} is not loaded and its hooks do not run", plugin.display());
    let gnu_personality = gnu();
    let mut lld_personality = Command::new(bald_test_support_base::bald_executable());
    lld_personality.arg("--no-fork");
    for (personality, mut command) in [("ld.bfd", gnu_personality), ("ld.lld", lld_personality)] {
        command
            .current_dir(t.dir.path())
            .arg("-o")
            .arg(&exe)
            .arg(&main)
            .args(["captured.in", "libz.so", "-L.", "-lh", "-plugin"])
            .arg(&plugin);
        let out = b43_output_within_timeout(&mut command);
        assert_success(&out);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(&unloaded), "{personality}: the unused plugin is reported:\n{stderr}");
        assert!(stderr.contains("compiler LTO plugins"), "{personality}: {stderr}");
    }
    // With IR the plugin is loaded and its hooks run, but a linker script
    // from add_input_file is refused rather than dropped.
    cc(&t, "gcc", &["-flto"], "ir.c", "int ir(void) { return 0; }\n");
    let mut command = gnu();
    command
        .current_dir(t.dir.path())
        .arg("-o")
        .arg(&exe)
        .arg(&main)
        .args(["ir.o", "-L.", "-lh", "-plugin"])
        .arg(&plugin);
    let out = b43_output_within_timeout(&mut command);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "a plugin-added linker script is not ignored:\n{stderr}");
    assert!(stderr.contains("inserted.ld") && stderr.contains("not an ELF object"), "{stderr}");
    // gcc passes its liblto_plugin to every link; without IR that is silent.
    let source = t.path("quiet.c");
    std::fs::write(&source, "int main(void) { return 0; }\n").unwrap();
    let out = driver(&t, "gcc").arg(&source).arg("-o").arg(t.path("quiet")).output().unwrap();
    assert_success(&out);
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// PR ld/33673 (and the base-symbol part of PR ld/33577): with
/// `.symver foo_base, foo@`, the dynamic linker bound a binary linked against
/// the old unversioned library to `foo@@VERS_1`, because the base symbol came
/// after it in DT_GNU_HASH/DT_HASH lookup order.
/// Checks that old and new binaries pick the right `foo` for every hash style.
#[test]
fn pr_33673_base_symbol_resolves_unversioned_references() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let unversioned = t.path("pr33577-unversioned.c");
    std::fs::write(&unversioned, "extern void bar (void);\nint foo (void) { bar (); return 0; }\n").unwrap();
    let versioned = t.path("pr33577-versioned.c");
    std::fs::write(
        &versioned,
        "extern void bar (void);\nint foo (void) { return 1; }\nint foo_base (void) { bar (); return 0; }\n\
         asm (\".symver foo_base, foo@\");\n",
    )
    .unwrap();
    let map = t.path("pr33577.map");
    std::fs::write(&map, "VERS_1 {\n  global:\n    foo;\n  local:\n    *;\n};\n").unwrap();
    let main = |expect: i32| {
        format!(
            "#include <stdio.h>\nextern int foo (void);\nvoid bar (void) {{}}\n\
             int main () {{ if (foo () == {expect}) printf (\"PASS\\n\"); return 0; }}\n"
        )
    };
    let main_a = t.path("pr33577a.c");
    std::fs::write(&main_a, main(0)).unwrap();
    let main_b = t.path("pr33577b.c");
    std::fs::write(&main_b, main(1)).unwrap();
    for style in ["sysv", "gnu", "both"] {
        let hash = format!("-Wl,--hash-style={style}");
        let dir_un = t.path(&format!("un-{style}"));
        let dir_v = t.path(&format!("v-{style}"));
        for (dir, source, extra) in [(&dir_un, &unversioned, None), (&dir_v, &versioned, Some(&map))] {
            std::fs::create_dir_all(dir).unwrap();
            let mut link = driver(&t, "gcc");
            link.args(["-shared", "-fPIC", &hash, "-Wl,-soname,libpr33577.so"]).arg(source);
            if let Some(map) = extra {
                link.arg(format!("-Wl,--version-script={}", map.display()));
            }
            assert_success(&link.arg("-o").arg(dir.join("libpr33577.so")).output().unwrap());
        }
        let exe_a = t.path(&format!("a-{style}"));
        let exe_b = t.path(&format!("b-{style}"));
        for (exe, source, dir) in [(&exe_a, &main_a, &dir_un), (&exe_b, &main_b, &dir_v)] {
            let mut link = driver(&t, "gcc");
            link.arg(&hash).arg(source).arg("-L").arg(dir).args(["-lpr33577", "-o"]).arg(exe);
            assert_success(&link.output().unwrap());
        }
        for (exe, dir, what) in [
            (&exe_a, &dir_un, "old binary, old library"),
            (&exe_a, &dir_v, "old binary, versioned library: foo@ (base)"),
            (&exe_b, &dir_v, "new binary, versioned library: foo@@VERS_1"),
        ] {
            let out = run_with_library_path(exe, dir);
            assert!(
                String::from_utf8_lossy(&out.stdout).contains("PASS"),
                "--hash-style={style}, {what}: {:?} {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

/// PR ld/33849: mixing SFrame format versions failed with "input SFrame
/// sections with different format versions prevent .sframe generation",
/// without naming the offending input.
/// Checks that the diagnostic names an input file.
#[test]
fn pr_33849_sframe_version_mismatch_names_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    // Hand-encoded tables, so the test needs no SFrame-capable assembler.
    let v2 = gas(
        &t,
        "as",
        &[],
        "sframe_v2.s",
        ".text\n.globl _start\n_start:\ncall second\nret\n.section .sframe,\"a\",@progbits\n.balign 8\n\
         .short 0xdee2\n.byte 2,0,3,0,-8,0\n.long 1,1,3,0,20\n.long _start - .\n.long 6,0,1\n.byte 0,0\n.short 0\n\
         .byte 0,3,8\n",
    );
    let v3 = gas(
        &t,
        "as",
        &[],
        "sframe_v3.s",
        ".text\n.globl second\nsecond: ret\n.section .sframe,\"a\",@0x6ffffff4\n.balign 8\n.short 0xdee2\n\
         .byte 3,4,3,0,-8,0\n.long 1,1,8,0,16\n.quad second - .\n.long 1,0\n.short 1\n.byte 0,0,0, 0,3,8\n",
    );
    let out = ld(&[], &[&v2, &v3], &t.path("mixed"));
    let stderr = rejected(&out);
    assert!(
        stderr.contains("sframe_v2.o") || stderr.contains("sframe_v3.o"),
        "the error names the input with the other SFrame version:\n{stderr}"
    );
}

/// Run `command`, failing the test if it has not finished within two minutes.
fn b43_output_within_timeout(command: &mut Command) -> Output {
    use std::process::Stdio;
    let mut child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let start = std::time::Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            return child.wait_with_output().unwrap();
        }
        if start.elapsed() > std::time::Duration::from_secs(120) {
            child.kill().ok();
            panic!("link did not finish (hang)");
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}
/// The contents of section `name` of a little-endian ELF64 file.
fn b43_section_bytes(file: &Path, name: &str) -> Vec<u8> {
    let data = std::fs::read(file).unwrap();
    let rd = |off: usize, width: usize| {
        let mut value = 0u64;
        for i in (0..width).rev() {
            value = (value << 8) | u64::from(data[off + i]);
        }
        value as usize
    };
    assert_eq!(&data[..6], b"\x7fELF\x02\x01", "not a little-endian ELF64 file");
    let (shoff, shentsize, shnum, shstrndx) = (rd(0x28, 8), rd(0x3a, 2), rd(0x3c, 2), rd(0x3e, 2));
    let strtab = rd(shoff + shstrndx * shentsize + 24, 8);
    for i in 0..shnum {
        let h = shoff + i * shentsize;
        let name_off = strtab + rd(h, 4);
        let end = data[name_off..].iter().position(|&b| b == 0).unwrap();
        if &data[name_off..name_off + end] == name.as_bytes() {
            let (offset, size) = (rd(h + 24, 8), rd(h + 32, 8));
            return data[offset..offset + size].to_vec();
        }
    }
    panic!("no section {name} in {}", file.display());
}
/// The `.dynsym` index of `symbol` (matching the name before any `@`).
fn b43_dynsym_index(file: &Path, symbol: &str) -> usize {
    let listing = readelf_stdout(&["--dyn-syms", "-W"], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(7).and_then(|name| name.split('@').next()) == Some(symbol))
        .unwrap_or_else(|| panic!("{symbol} not in .dynsym:\n{listing}"));
    line.split_whitespace().next().unwrap().trim_end_matches(':').parse().unwrap()
}
