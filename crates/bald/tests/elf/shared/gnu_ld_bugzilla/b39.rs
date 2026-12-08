//! Batch b39: GNU ld bugzilla PRs 31848-32367 (GOT/TLS checks, LTO wrapping, PLT SFrame, note placement).

use super::*;

/// `(name, address, file offset, size, flags)` of each section in `readelf -SW` order (index 0 left out).
fn b39_sections(image: &Path) -> Vec<(String, u64, u64, u64, String)> {
    let mut sections = Vec::new();
    for line in readelf_stdout(&["-SW"], image).lines() {
        let Some((head, rest)) = line.split_once(']') else { continue };
        if !head.trim_start().starts_with('[') || head.contains("Nr") || head.trim_end().ends_with(" 0") {
            continue;
        }
        let cols: Vec<&str> = rest.split_whitespace().collect();
        if cols.len() < 9 {
            continue;
        }
        let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
        // Name Type Address Off Size ES [Flg] Lk Inf Al: the flags column is empty for some sections.
        let flags = if cols.len() >= 10 { cols[6].to_owned() } else { String::new() };
        sections.push((cols[0].to_owned(), hex(cols[2]), hex(cols[3]), hex(cols[4]), flags));
    }
    sections
}

fn b39_section(image: &Path, name: &str) -> (u64, u64, u64) {
    let found = b39_sections(image).into_iter().find(|s| s.0 == name);
    let (_, address, offset, size, _) = found.unwrap_or_else(|| panic!("no {name} in {}", image.display()));
    (address, offset, size)
}

/// `(offset, vaddr, filesz, memsz, flags)` of each PT_LOAD.
fn b39_loads(image: &Path) -> Vec<(u64, u64, u64, u64, String)> {
    let hex = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap();
    readelf_stdout(&["-lW"], image)
        .lines()
        .filter(|line| line.trim_start().starts_with("LOAD "))
        .map(|line| {
            let cols: Vec<&str> = line.split_whitespace().collect();
            let flags = cols[6..cols.len() - 1].concat();
            (hex(cols[1]), hex(cols[2]), hex(cols[4]), hex(cols[5]), flags)
        })
        .collect()
}

/// Does the host assembler emit SFrame and objdump dump it?
fn b39_sframe_tools(t: &TestDir) -> bool {
    write(t, "probe.s", ".text\n.cfi_startproc\nret\n.cfi_endproc\n");
    let probe = Command::new("as").arg("--gsframe").arg(t.path("probe.s")).arg("-o").arg(t.path("probe.o")).output();
    let dump = Command::new("objdump").arg("--help").output();
    let ok = probe.is_ok_and(|o| o.status.success())
        && dump.is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains("--sframe"));
    if !ok {
        eprintln!("skipping: as --gsframe / objdump --sframe unavailable");
    }
    ok
}

/// SFrame FDEs from `objdump --sframe`: `(pc, size, [(start, cfa)])`, where `start` is
/// an offset for a repeated (`[m]`) FDE.
fn b39_sframe_fdes(image: &Path) -> Vec<(u64, u64, Vec<(u64, String)>)> {
    let mut fdes: Vec<(u64, u64, Vec<(u64, String)>)> = Vec::new();
    for line in objdump(&["--sframe"], image).lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("func idx [") {
            let pc = rest.split("pc = 0x").nth(1).unwrap().split(',').next().unwrap();
            let size = rest.split("size = ").nth(1).unwrap().split(' ').next().unwrap();
            fdes.push((u64::from_str_radix(pc, 16).unwrap(), size.parse().unwrap(), Vec::new()));
        } else if let (Some(fde), Some(start)) = (fdes.last_mut(), line.split_whitespace().next()) {
            if start.len() == 16 && start.bytes().all(|b| b.is_ascii_hexdigit()) {
                let cfa = line.split_whitespace().nth(1).unwrap().to_owned();
                fde.2.push((u64::from_str_radix(start, 16).unwrap(), cfa));
            }
        }
    }
    fdes
}

/// Every 16-byte slot of every `.plt*` section is covered by an SFrame FDE.
#[track_caller]
fn b39_assert_plt_sframe_coverage(image: &Path, what: &str) {
    let fdes = b39_sframe_fdes(image);
    let plts: Vec<_> = b39_sections(image).into_iter().filter(|s| s.0.starts_with(".plt")).collect();
    assert!(!plts.is_empty(), "{what}: no PLT section");
    for (name, address, _, size, _) in plts {
        for at in (address..address + size).step_by(16) {
            assert!(
                fdes.iter().any(|(pc, len, _)| (*pc..pc + len).contains(&at)),
                "{what}: {name} at {at:#x} has no SFrame FDE: {fdes:x?}"
            );
        }
    }
}

/// PR ld/31848: on AArch64 a GOT entry for an absolute symbol got an
/// R_AARCH64_RELATIVE in a PIE, so the loader added the load base to it.
/// Checks the PIE has no dynamic relocations and its GOT holds the plain value 42.
#[test]
fn pr_31848_aarch64_got_entries_of_absolute_symbols_are_not_relocated() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let mut src = String::from(".text\n.global _start\n_start:\n");
    for sym in ["sym_global_abs", "sym_weak_abs", "sym_hidden_abs", "sym_forced_local_abs", "sym_local_abs"] {
        src.push_str(&format!(" adrp x0, :got:{sym}\n ldr x0, [x0, :got_lo12:{sym}]\n"));
    }
    src.push_str(
        ".global sym_global_abs\n.set sym_global_abs, 42\n.weak sym_weak_abs\n.set sym_weak_abs, 42\n\
         .global sym_hidden_abs\n.hidden sym_hidden_abs\n.set sym_hidden_abs, 42\n\
         .global sym_forced_local_abs\n.set sym_forced_local_abs, 42\n.set sym_local_abs, 42\n",
    );
    let obj = gas(&t, "aarch64-linux-gnu-as", &[], "abs-got.s", &src);
    write(&t, "abs-got.lds", "{ local: sym_forced_local_abs; };\n");
    let script = format!("--version-script={}", t.path("abs-got.lds").display());
    for extra in [&[][..], &["-z", "pack-relative-relocs"]] {
        let out = t.path("a.out");
        assert_success(&ld(&[&["-pie", script.as_str()][..], extra].concat(), &[&obj], &out));
        let relocs = readelf_stdout(&["-rW"], &out);
        assert!(!relocs.contains("R_AARCH64_"), "{extra:?}: an absolute value needs no relocation:\n{relocs}");
        assert!(!relocs.contains("Relocation section '.relr"), "{extra:?}:\n{relocs}");
        let mut words = Vec::new();
        for line in objdump(&["-s", "-j", ".got"], &out).lines().filter(|l| l.starts_with(' ')) {
            let hex = line.trim_start().split("  ").next().unwrap();
            words.extend(hex.split_whitespace().skip(1).map(str::to_owned));
        }
        let slots: Vec<String> = words.chunks(2).map(|w| w.concat()).collect();
        assert!(slots.iter().any(|s| s == "2a00000000000000"), "{extra:?}: GOT {slots:?}");
    }
}

/// PR ld/31850: AArch64 kept GOT entries and dynamic relocations for GOT and
/// data references that live only in /DISCARD/ed sections.
/// Checks the shared library has no dynamic relocations and no GOT slots beyond the header.
#[test]
fn pr_31850_aarch64_discarded_references_need_no_got_entries() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "bug3.s",
        ".text\nsym_local:\n nop\n.global sym_global\nsym_global:\n nop\n\
         .global sym_hidden\n.hidden sym_hidden\nsym_hidden:\n nop\n\
         .section .discard.text,\"ax\"\ndiscard_text:\n adrp x0, :got:sym_local\n adrp x0, :got:sym_global\n\
         .section .discard.data,\"a\"\ndiscard_data:\n.xword sym_global\n.xword sym_hidden\n",
    );
    write(
        &t,
        "bug.ld",
        "OUTPUT_ARCH(aarch64)\nSECTIONS\n{\n  /DISCARD/ : { *(.discard.*) }\n  . = 0x10000;\n\
         .text : { *(.text) }\n  . = 0x20000;\n  .got  : { *(.got) }\n}\n",
    );
    let out = t.path("a.so");
    let script = t.path("bug.ld");
    assert_success(&ld(&["-shared", "-T", script.to_str().unwrap()], &[&obj], &out));
    let relocs = readelf_stdout(&["-rW"], &out);
    assert!(!relocs.contains("R_AARCH64_"), "relocations for discarded references:\n{relocs}");
    if let Some(got) = b39_sections(&out).into_iter().find(|s| s.0 == ".got") {
        assert!(got.3 <= 8, "GOT entries for discarded references: .got is {:#x} bytes", got.3);
    }
}

/// PR ld/31921: on Arm with `.ARM.exidx` placed inside a RAM output section
/// loaded from flash (`>RAM AT> FLASH`), `.init` pieces after it overlapped,
/// so `_init` fell through into `_fini`.
/// Checks `_init` holds crti's prologue followed by crtn's epilogue, after the exception index.
#[test]
fn pr_31921_arm_init_after_exidx_in_lma_vma_section_stays_whole() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let asm = |name: &str, src: &str| gas(&t, "arm-linux-gnueabihf-as", &["-march=armv8-m.main"], name, src);
    let crti = asm(
        "crti.s",
        " .syntax unified\n .thumb\n .section .init,\"ax\",%progbits\n .align 2\n .global _init\n .thumb_func\n\
         _init:\n push {r3, r4, r5, r6, r7, lr}\n .section .fini,\"ax\",%progbits\n .align 2\n .global _fini\n\
         .thumb_func\n_fini:\n push {r3, r4, r5, r6, r7, lr}\n",
    );
    let crtn = asm(
        "crtn.s",
        " .syntax unified\n .thumb\n .section .init,\"ax\",%progbits\n pop {r3, r4, r5, r6, r7}\n pop {r3}\n\
         mov lr, r3\n bx lr\n .section .fini,\"ax\",%progbits\n pop {r3, r4, r5, r6, r7}\n pop {r3}\n\
         mov lr, r3\n bx lr\n",
    );
    let main = asm(
        "main.s",
        " .syntax unified\n .thumb\n .text\n .global _start\n .thumb_func\n .type _start,%function\n_start:\n\
         .fnstart\n bl _init\n b .\n .fnend\n .global f\n .thumb_func\n .type f,%function\nf:\n .fnstart\n\
         .save {r4, lr}\n push {r4, lr}\n pop {r4, pc}\n .fnend\n .global __aeabi_unwind_cpp_pr0\n .thumb_func\n\
         __aeabi_unwind_cpp_pr0: bx lr\n .data\n .word 1\n",
    );
    write(
        &t,
        "bad.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 64K\n RAM (xrw) : ORIGIN = 0x20000000, LENGTH = 64K }\n\
         ENTRY(_start)\nSECTIONS {\n  .text : { *(.text*) } >FLASH\n  .data : {\n    *(.data*)\n    . = ALIGN(4);\n\
         __exidx_start = .;\n    *(.ARM.exidx*)\n    __exidx_end = .;\n    *(.init)\n    *(.fini)\n\
         } >RAM AT> FLASH\n}\n",
    );
    let out = t.path("bad.elf");
    let script = t.path("bad.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&main, &crti, &crtn], &out));
    let dis = tool_stdout("arm-linux-gnueabihf-objdump", &["-d", "-j", ".data"], &out);
    let init = dis.split("<_init>:").nth(1).and_then(|s| s.split("<_fini>:").next()).expect(&dis);
    let push = init.find("push").expect(init);
    let pop = init.find("pop").expect(init);
    let ret = init.find("bx\tlr").expect(init);
    assert!(push < pop && pop < ret, "_init is not crti's prologue then crtn's epilogue:\n{init}");
    let symbols = nm(&[], &out);
    let addr = |name: &str| {
        let line = symbols.lines().find(|l| l.ends_with(&format!(" {name}"))).expect(&symbols);
        u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
    };
    assert!(addr("__exidx_start") < addr("__exidx_end"), "{symbols}");
    assert!(addr("__exidx_end") <= addr("_init"), "the exception index overlaps .init:\n{symbols}");
}

const B39_PR31956A: &str = "extern void parse_line(void);\nvoid _cmocka_run_group_tests(void *p) { (void)p; }\n\
                            void argv_parse_cmd(void) { parse_line(); }\n";
const B39_PR31956B: &str = "struct CMUnitTest { void *test_func; };\nextern void _cmocka_run_group_tests(void *);\n\
                            extern void argv_parse_cmd(void);\nvoid __wrap_parse_line(void) {}\n\
                            void foo (void) { argv_parse_cmd(); }\nstruct CMUnitTest main_tests = { foo };\n\
                            int main (void) { _cmocka_run_group_tests (&main_tests); return 0; }\n";

/// PR ld/31956: with GCC LTO, `--wrap=parse_line` left `__wrap_parse_line`
/// undefined (the plugin was told the IR wrapper was unreferenced), and
/// `--wrap=malloc` of a builtin failed the same way.
/// Checks both orders of the two LTO objects link and run, and the malloc wrapper links and runs.
#[test]
fn pr_31956_lto_wrapper_definitions_are_kept() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = cc(&t, "gcc", &["-O2", "-flto"], "pr31956a.c", B39_PR31956A);
    let b = cc(&t, "gcc", &["-O2", "-flto"], "pr31956b.c", B39_PR31956B);
    for (name, inputs) in [("ab", [&a, &b]), ("ba", [&b, &a])] {
        let exe = t.path(name);
        let flags = ["-O2", "-flto", "-Wl,--wrap=parse_line"];
        assert_success(&link_with(driver(&t, "gcc"), &flags, &[inputs[0].as_path(), inputs[1].as_path()], &exe));
        assert_eq!(run(&exe).status.code(), Some(0), "{name}");
    }
    let c = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "pr31956c.c",
        "#include <stdlib.h>\nextern void *__real_malloc (size_t);\n\
         void *__wrap_malloc (size_t n) { if (n == 0) return NULL; else return __real_malloc (n); }\n\
         int main (void) { void *ptr = malloc (30); return ptr == NULL ? 1 : 0; }\n",
    );
    let exe = t.path("malloc");
    assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto", "-Wl,--wrap=malloc"], &[&c], &exe));
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/32017: invalid TLS descriptor and IE sequences (a `mov` where
/// `lea` is required, a call through a register other than RAX/EAX, an APX
/// `xor` with a GOTTPOFF operand) were silently mis-relaxed instead of rejected.
/// Checks each executable link is refused with a diagnostic, or (APX) left unrelaxed.
#[test]
fn pr_32017_invalid_tls_transition_sequences_are_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let tdata64 = ".globl foo\n.section .tdata,\"awT\",@progbits\n.align 8\n\
                   .type foo, @object\n.size foo, 8\nfoo: .quad 100\n";
    let tdata32 = ".section .tdata,\"awT\",@progbits\n.align 4\n.type foo, @object\n.size foo, 4\nfoo: .long 100\n";
    let cases = [
        ("tlsdesc3.s", "--64", "-melf_x86_64", "movq foo@tlsdesc(%rip), %rax\n call *foo@tlscall(%rax)\n", tdata64),
        ("tlsdesc4.s", "--64", "-melf_x86_64", "leaq foo@tlsdesc(%rip), %rcx\n call *foo@tlscall(%rcx)\n", tdata64),
        ("tlsgdesc1.s", "--32", "-melf_i386", "movl foo@tlsdesc(%ebx), %eax\n call *foo@tlscall(%eax)\n", tdata32),
        ("tlsgdesc2.s", "--32", "-melf_i386", "leal foo@tlsdesc(%ebx), %ecx\n call *foo@tlscall(%ecx)\n", tdata32),
    ];
    for (name, mode, emulation, code, tdata) in cases {
        let obj = gas(&t, "as", &[mode], name, &format!(".text\n.globl _start\n_start:\n {code}{tdata}"));
        let out = t.path(&format!("{name}.out"));
        rejected(&ld(&[emulation], &[&obj], &out));
    }
    // xorq %rax, foo@GOTTPOFF(%rip), %rax (APX NDD): it cannot become local-exec.
    write(
        &t,
        "tlsie5.s",
        ".text\n.globl _start\n_start:\n.byte 0x62, 0xf4, 0xfc, 0x18, 0x33, 0x05\n\
         .reloc ., R_X86_64_CODE_6_GOTTPOFF, foo-4\n.long 0\nmovq (%rax), %rax\n.globl foo\n\
         .section .tdata,\"awT\",@progbits\n.align 4\n.type foo, @object\n.size foo, 4\nfoo: .long 100\n",
    );
    let obj = t.path("tlsie5.o");
    if !Command::new("as").arg(t.path("tlsie5.s")).arg("-o").arg(&obj).output().unwrap().status.success() {
        eprintln!("skipping the APX case: the assembler lacks R_X86_64_CODE_6_GOTTPOFF");
        return;
    }
    let out = t.path("tlsie5");
    let result = ld(&["-melf_x86_64"], &[&obj], &out);
    no_crash(&result);
    if result.status.success() {
        let text = objdump(&["-d", "-j", ".text"], &out);
        assert!(text.contains("62 f4 fc 18 33 05"), "the xor was rewritten:\n{text}");
    }
}

/// PR ld/32067: `-Wl,--oformat,binary` through the compiler driver (which
/// loads the LTO plugin) crashed ld on an ELF-only code path.
/// Checks i386 and x86-64 raw binaries come out with the expected bytes.
#[test]
fn pr_32067_oformat_binary_through_the_driver() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "start.s", ".text\n.globl _start\n_start: call foo\n hlt\n.section .note.GNU-stack\n");
    write(&t, "pr32067.s", ".text\n.globl foo\nfoo:\n ret\n.section .note.GNU-stack\n");
    for mode in ["-m32", "-m64"] {
        let out = t.path(&format!("bin{mode}"));
        let flags = [mode, "-nostdlib", "-nostartfiles", "-Wl,--oformat,binary"];
        let inputs = [t.path("start.s"), t.path("pr32067.s")];
        let result = link_with(driver(&t, "gcc"), &flags, &[&inputs[0], &inputs[1]], &out);
        assert_success(&result);
        assert_eq!(std::fs::read(&out).unwrap(), [0xe8, 1, 0, 0, 0, 0xf4, 0xc3], "{mode}");
    }
}

fn b39_pr32083_inputs(t: &TestDir) -> (PathBuf, PathBuf) {
    let exec = cc(
        t,
        "gcc",
        &["-fcommon", "-flto"],
        "exec.c",
        "#include <stdio.h>\nint foo;\nint main()\n{\n  if (foo == 1)\n    printf (\"PASS\\n\");\n  return 0;\n}\n",
    );
    let y = cc(t, "gcc", &["-fcommon", "-flto"], "y.c", "int foo;\nvoid func (void) {}\n");
    let lib = t.path("liby.a");
    checked(Command::new("ar").arg("rc").arg(&lib).arg(&y));
    (exec, lib)
}

/// PR ld/32083: a common symbol resolved against an LTO archive member's
/// common made ld hand the unused member to the plugin, and with the archive
/// listed twice LTO failed with "multiple prevailing defs for 'func'".
/// Checks the link succeeds and the program runs.
#[test]
fn pr_32083_lto_common_with_archive_listed_twice_links() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let (exec, lib) = b39_pr32083_inputs(&t);
    let exe = t.path("y");
    assert_success(&link_with(driver(&t, "gcc"), &["-fcommon", "-flto"], &[&exec, &lib, &lib], &exe));
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/32153: with GCC's LTO plugin and `-plugin LLVMgold.so` both loaded,
/// a ThinLTO object was claimed twice ("Expected at most one ThinLTO module
/// per bitcode file").
/// Checks the gcc-driven link of a clang `-flto=thin` object succeeds and runs.
#[test]
fn pr_32153_thinlto_object_with_llvmgold_beside_gcc_plugin() {
    if !elf_x86_64_host() || !have(&["clang"]) {
        return;
    }
    let out = Command::new("clang").arg("-print-file-name=LLVMgold.so").output().unwrap();
    let plugin = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    if !plugin.is_absolute() || !plugin.exists() {
        eprintln!("skipping: clang's LLVMgold.so is not available");
        return;
    }
    let t = TestDir::new();
    let obj = cc(&t, "clang", &["-flto=thin"], "a.c", "int main (void) { return 0; }\n");
    let exe = t.path("a");
    let flag = format!("-Wl,-plugin,{}", plugin.display());
    assert_success(&link_with(driver(&t, "gcc"), &[flag.as_str()], &[&obj], &exe));
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// PR ld/32183: RISC-V `%pcrel_hi`/`%pcrel_lo` to a symbol a shared library
/// cannot bind locally gave a confusing "%pcrel_lo missing matching
/// %pcrel_hi" error (LLD says to recompile with -fPIC).
/// Checks the shared link is refused with a clean diagnostic naming -fPIC.
#[test]
fn pr_32183_riscv_pcrel_to_a_preemptible_symbol_in_a_shared_library() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "b.s",
        " .text\n .globl f\nf:\n1: auipc a0, %pcrel_hi(undef)\n addi a0, a0, %pcrel_lo(1b)\n ret\n",
    );
    let out = t.path("b.so");
    let stderr = rejected(&ld(&["-shared"], &[&obj], &out));
    assert!(stderr.contains("-fPIC"), "{stderr}");
    assert!(!stderr.contains("missing matching"), "{stderr}");
}

/// PR ld/32191: with `--rosegment -z separate-code`, `.note.gnu.property`
/// was placed in the executable PT_LOAD.
/// Checks the property note is in a non-executable PT_LOAD.
#[test]
fn pr_32191_rosegment_keeps_the_property_note_out_of_the_code_segment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &["--64", "-mx86-used-note=yes"],
        "pr32191.s",
        "\t.text\n\t.global foo\nfoo:\n\t.nops 4\n\t.section\t.note.GNU-stack,\"\",@progbits\n",
    );
    let out = t.path("pr32191.so");
    let flags = ["-shared", "-m", "elf_x86_64", "-z", "separate-code", "--build-id", "--rosegment"];
    assert_success(&ld(&flags, &[&obj], &out));
    let (address, _, _) = b39_section(&out, ".note.gnu.property");
    let loads = b39_loads(&out);
    let load = loads.iter().find(|l| (l.1..l.1 + l.3).contains(&address)).expect("note not in a PT_LOAD");
    assert!(!load.4.contains('E'), ".note.gnu.property is in an executable segment: {loads:x?}");
}

fn b39_plt_objects(t: &TestDir) -> (PathBuf, PathBuf) {
    let foo = gas(t, "as", &["--gsframe"], "foo.s", ".globl foo\nfoo:\n.section .note.GNU-stack,\"\",@progbits\n");
    let bar = cc(
        t,
        "gcc",
        &["-O2", "-Wa,--gsframe", "-fPIC"],
        "bar.c",
        "void foo();\nunsigned long var;\nvoid test () {\n  var = (unsigned long)foo;\n  foo ();\n}\n",
    );
    (foo, bar)
}

/// PR ld/32296: for `-z ibtplt`, the SFrame FDE of the lazy PLT entries
/// changed the CFA at the non-IBT offset (0xb), and `.plt.sec` claimed the
/// CFA was sp+16.
/// Checks the IBT PLT entries' CFA changes after the push at offset 9 and `.plt.sec` keeps sp+8.
#[test]
fn pr_32296_sframe_for_ibt_plt_entries_and_plt_sec() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b39_sframe_tools(&t) {
        return;
    }
    let foo = gas(
        &t,
        "as",
        &["--gsframe"],
        "foo.s",
        ".text\n.globl bar\n.type bar, @function\nbar:\n.cfi_startproc\n subq $8, %rsp\n.cfi_def_cfa_offset 16\n\
         call bar@PLT\n addq $8, %rsp\n.cfi_def_cfa_offset 8\n ret\n.cfi_endproc\n.size bar, .-bar\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let bar = gas(
        &t,
        "as",
        &["--gsframe"],
        "bar.s",
        ".text\n.globl foo\n.type foo, @function\nfoo:\n.cfi_startproc\n call bar@PLT\n xorl %eax, %eax\n ret\n\
         .cfi_endproc\n.size foo, .-foo\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let out = t.path("pltsec.so");
    assert_success(&ld(&["-shared", "-z", "ibtplt"], &[&foo, &bar], &out));
    let fdes = b39_sframe_fdes(&out);
    let (plt, _, plt_size) = b39_section(&out, ".plt");
    let (sec, _, _) = b39_section(&out, ".plt.sec");
    assert!(plt_size > 16, "no lazy PLT entries");
    let fres = |pc: u64| fdes.iter().find(|f| f.0 == pc).map(|f| f.2.clone()).unwrap_or_else(|| panic!("{fdes:x?}"));
    let entries = fres(plt + 16);
    assert_eq!(entries, [(0, "sp+8".to_owned()), (9, "sp+16".to_owned())], "IBT lazy PLT entries: {fdes:x?}");
    assert_eq!(fres(sec), [(0, "sp+8".to_owned())], ".plt.sec: {fdes:x?}");
}

/// PR ld/32297: `-z ibtplt` with a function whose address is taken (no
/// `.plt.sec` entry needed for it in GNU ld) hit an assertion writing the
/// PLT's SFrame.
/// Checks the link succeeds and every PLT section is covered by SFrame FDEs.
#[test]
fn pr_32297_sframe_ibtplt_with_address_taken_function() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b39_sframe_tools(&t) {
        return;
    }
    let (foo, bar) = b39_plt_objects(&t);
    let out = t.path("pltsec.so");
    assert_success(&ld(&["-shared", "-z", "ibtplt"], &[&foo, &bar], &out));
    b39_assert_plt_sframe_coverage(&out, "-z ibtplt");
}

/// PR ld/32298: no SFrame information was generated for `.plt.got`.
/// Checks every PLT section (including any `.plt.got`) is covered by SFrame FDEs, lazy and with `-z now`.
#[test]
fn pr_32298_sframe_covers_every_plt_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b39_sframe_tools(&t) {
        return;
    }
    let (foo, bar) = b39_plt_objects(&t);
    for bind in ["now", "lazy"] {
        let out = t.path(&format!("plt-{bind}.so"));
        assert_success(&ld(&["-shared", "-z", bind], &[&foo, &bar], &out));
        b39_assert_plt_sframe_coverage(&out, bind);
    }
}

/// PR ld/32300: `--dependency-file` left out the link's own objects and the
/// shared libraries found through `-l`.
/// Checks the dependency file names both the object and the library.
#[test]
fn pr_32300_dependency_file_lists_objects_and_libraries() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-fPIC"], "foo.c", "int foo(void){return 1;}\n");
    assert_success(&ld(&["-shared"], &[&foo], &t.path("libfoo.so")));
    let main = cc(&t, "gcc", &["-fPIC"], "main.c", "int foo(void); int bar(void){return foo()-1;}\n");
    let deps = t.path("link.d");
    let dir = t.dir.path().to_str().unwrap().to_owned();
    let dependency = format!("--dependency-file={}", deps.display());
    assert_success(&ld(&["-shared", dependency.as_str(), "-L", dir.as_str(), "-lfoo"], &[&main], &t.path("out.so")));
    let text = std::fs::read_to_string(&deps).unwrap();
    assert!(text.contains("main.o"), "{text}");
    assert!(text.contains("libfoo.so"), "{text}");
}

/// PR ld/32341: orphan note sections were placed after the non-alloc
/// sections, breaking the contiguous group of SHF_ALLOC section indices and
/// costing an extra PT_LOAD.
/// Checks SHF_ALLOC sections are contiguous and, with `--rosegment`, at most three PT_LOADs are used.
#[test]
fn pr_32341_alloc_section_indices_stay_contiguous() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "pr32341.s",
        "\t.text\n\t.type _start,\"function\"\n\t.global _start\n_start:\n\t.dc.a 0\n\
         \t.section .rodata,\"a\",%progbits\n\t.zero 8\n\t.section .bss,\"aw\",%nobits\n\t.zero 8\n\
         \t.section\t.note.ABI-tag,\"a\",%progbits\n\t.align 4\n\t.zero 32\n\t.ident\t\"GCC: (GNU) 14.2.1\"\n\
         \t.section\t.note.GNU-stack,\"\",%progbits\n",
    );
    for (name, flags) in
        [("pr", &["--build-id", "-z", "separate-code", "-z", "relro", "--rosegment"][..]), ("plain", &["--build-id"])]
    {
        let out = t.path(name);
        assert_success(&ld(flags, &[&obj], &out));
        let sections = b39_sections(&out);
        let alloc: Vec<usize> = (0..sections.len()).filter(|&i| sections[i].4.contains('A')).collect();
        assert!(!alloc.is_empty());
        assert_eq!(alloc.last().unwrap() - alloc[0] + 1, alloc.len(), "{name}: {sections:?}");
        if name == "pr" {
            let loads = b39_loads(&out);
            assert!(loads.len() <= 3, "{name}: an extra PT_LOAD {loads:x?}");
        }
    }
}

/// PR ld/31956 (follow-up): a wrapper whose wrapped symbol nothing references
/// must not be reported to the LTO plugin as referenced, so LTO drops it.
/// Checks an unused `__wrap_parse_line` is not in the output.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 31956): GCC LTO: unused __wrap_parse_line reported PREVAILING_DEF so kept (upstream expects removal)"]
fn pr_31956_unused_lto_wrapper_is_dropped() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "void __wrap_parse_line(void) {}\nint main (void) { return 0; }\n";
    let d = cc(&t, "gcc", &["-O2", "-flto"], "pr31956d.c", source);
    let exe = t.path("d");
    assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto", "-Wl,--wrap=parse_line"], &[&d], &exe));
    let symbols = nm(&[], &exe);
    assert!(!symbols.lines().any(|l| l.ends_with("parse_line")), "an unused wrapper survived LTO:\n{symbols}");
}

/// PR ld/32100: `--rosegment` moved `.note.gnu.build-id` away from the start
/// of the file; core dumps include only the first page, where GDB looks for it.
/// Checks the build-id note lies within the first page, in the PT_LOAD at file offset 0.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 32100): --rosegment puts .note.gnu.build-id at file offset 0x1000 instead of the first page"]
fn pr_32100_rosegment_keeps_the_build_id_in_the_first_page() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "s.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    for (name, flags) in [
        ("exe", &["--rosegment", "-z", "separate-code"][..]),
        ("pie", &["--rosegment", "-pie"]),
        ("so", &["--rosegment", "-shared"]),
    ] {
        let out = t.path(name);
        assert_success(&ld(&[&["--build-id"][..], flags].concat(), &[&obj], &out));
        let (_, offset, size) = b39_section(&out, ".note.gnu.build-id");
        let first = b39_loads(&out).into_iter().find(|l| l.0 == 0).expect("a PT_LOAD at offset 0");
        assert!(
            offset + size <= first.2.min(0x1000),
            "{name}: build-id at file offset {offset:#x} is not in the first page / first PT_LOAD {first:x?}"
        );
    }
}

/// PR ld/32123: `call *x@tlscall(%rcx)` (descriptor not in RAX/EAX) was
/// only rejected when a TLS transition happened; in a shared library it
/// linked and crashed in `_dl_tlsdesc_return`.
/// Checks x86-64 and i386 shared links of such calls are refused.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 32123): accepts `call *x@tlscall(%rcx)` (wrong register) in -shared; GNU rejects"]
fn pr_32123_tlsdesc_call_through_the_wrong_register_is_rejected_without_relaxation() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let cases = [
        (
            "x64.s",
            "--64",
            "-melf_x86_64",
            ".text\n.globl get_ld\n.type get_ld, @function\nget_ld:\n subq $8, %rsp\n\
             leaq ld@TLSDESC(%rip), %rcx\n call *ld@TLSCALL(%rcx)\n addq %fs:0, %rax\n addq $8, %rsp\n ret\n\
             .section .tbss,\"awT\",@nobits\n.globl ld\nld: .zero 8\n",
        ),
        (
            "x86.s",
            "--32",
            "-melf_i386",
            ".text\n.globl get_ld\nget_ld:\n leal ld@tlsdesc(%ebx), %ecx\n call *ld@tlscall(%ecx)\n ret\n\
             .section .tbss,\"awT\",@nobits\n.globl ld\nld: .zero 4\n",
        ),
    ];
    for (name, mode, emulation, src) in cases {
        let obj = gas(&t, "as", &[mode], name, src);
        let out = t.path(&format!("{name}.so"));
        rejected(&ld(&[emulation, "-shared"], &[&obj], &out));
    }
}

/// PR ld/32083: an archive member whose only match is a common symbol is not
/// extracted (as without LTO), so the unused LTO member is not in the output.
/// Checks `func` from the unused member is not defined in the executable.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 32083): with LTO a common symbol pulls an archive member defining func (not without LTO)"]
fn pr_32083_common_does_not_pull_an_lto_archive_member() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let (exec, lib) = b39_pr32083_inputs(&t);
    let exe = t.path("y1");
    assert_success(&link_with(driver(&t, "gcc"), &["-fcommon", "-flto"], &[&exec, &lib], &exe));
    let symbols = nm(&[], &exe);
    assert!(!symbols.lines().any(|l| l.ends_with(" func")), "the unused LTO member was linked in:\n{symbols}");
}

/// PR ld/32131: an i386 general-dynamic sequence written with `movl` instead
/// of `leal` cannot be relaxed; GNU ld rejects the executable link, while
/// linking it unrelaxed gives a program that crashes.
/// Checks the link is refused or the program works.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 32131): i386 GD sequence with movl linked unrelaxed; program segfaults (GNU rejects)"]
fn pr_32131_i386_gd_sequence_with_mov_is_not_silently_broken() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let main = t.path("m.c");
    std::fs::write(
        &main,
        "extern int * get_gd (void);\n__thread int gd = 4;\nint main () { return get_gd () == &gd ? 0 : 1; }\n",
    )
    .unwrap();
    let probe = t.path("probe.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    if !link_with(driver(&t, "gcc"), &["-m32"], &[&probe], &t.path("probe")).status.success() {
        eprintln!("skipping: no i386 C library");
        return;
    }
    let gd = gas(
        &t,
        "as",
        &["--32"],
        "tls-gd1.s",
        ".text\n.globl get_gd\n.type get_gd, @function\nget_gd:\n pushl %ebx\n call __x86.get_pc_thunk.bx\n\
         addl $_GLOBAL_OFFSET_TABLE_, %ebx\n subl $8, %esp\n movl gd@tlsgd(,%ebx,1), %eax\n\
         call ___tls_get_addr@PLT\n addl $8, %esp\n popl %ebx\n ret\n\
         .section .text.__x86.get_pc_thunk.bx,\"axG\",@progbits,__x86.get_pc_thunk.bx,comdat\n\
         .globl __x86.get_pc_thunk.bx\n.hidden __x86.get_pc_thunk.bx\n.type __x86.get_pc_thunk.bx, @function\n\
         __x86.get_pc_thunk.bx:\n movl (%esp), %ebx\n ret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let exe = t.path("x");
    let out = link_with(driver(&t, "gcc"), &["-m32"], &[&main, &gd], &exe);
    if out.status.success() {
        let ran = run(&exe);
        assert_eq!(ran.status.code(), Some(0), "an unrelaxable GD sequence was linked into a broken program: {ran:?}");
    } else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stderr.contains("panicked"), "{stderr}");
    }
}
