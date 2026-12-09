//! Batch b41: GNU ld PRs 32787-33238.

use super::*;

/// Does the host `as` accept `--gsframe`?
fn b41_as_has_sframe(t: &TestDir) -> bool {
    let src = t.path("probe.s");
    std::fs::write(&src, ".text\n").unwrap();
    let ok = Command::new("as")
        .args(["--gsframe", "-o"])
        .arg(t.path("probe.o"))
        .arg(&src)
        .output()
        .is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: as does not accept --gsframe");
    }
    ok
}

/// The value of `symbol` in `nm` output, if listed.
fn b41_nm_value(nm_out: &str, symbol: &str) -> Option<u64> {
    nm_out.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == symbol).then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

fn b41_hex(field: &str) -> u64 {
    u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap()
}

/// PR ld/32787: with `--build-id` and a linker script placing
/// `.note.gnu.build-id` in a NOLOAD output section, ld wrote the note over
/// the following file contents, corrupting `.strtab`.
/// Checks the symbol table of the output is intact and readable.
#[test]
fn pr_32787_noload_build_id_note_keeps_symtab_intact() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "start.s",
        "\t.text\n\t.global start\nstart:\n\t.global _start\n_start:\n\t.global main\nmain:\n\t.dc.a 0\n",
    );
    write(
        &t,
        "pr32787.t",
        "SECTIONS {\n  . = SIZEOF_HEADERS;\n  .text : { *(.text) }\n  .data : { _data_start = .; *(.data) }\n  \
         .note.gnu.build-id (NOLOAD) : { *(.note.gnu.build-id) }\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let exe = t.path("tst.elf");
    let script = t.path("pr32787.t");
    let script_arg = format!("-T{}", script.display());
    assert_success(&ld(&["--build-id", &script_arg], &[&object], &exe));
    let out = Command::new("objdump").arg("-t").arg(&exe).output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && stderr.is_empty(), "{stderr}");
    for name in ["start", "_start", "main", "_data_start"] {
        assert!(stdout.lines().any(|l| l.ends_with(&format!(" {name}"))), "{name} missing:\n{stdout}");
    }
}

/// PR ld/32818: on AArch64, `-z memory-seal` made ld pick the PLT without
/// BTI landing pads although every input was BTI-marked.
/// Checks a BTI shared library linked with `-z memory-seal` keeps the BTI
/// property and its PLT header starts with `bti c`.
#[test]
fn pr_32818_aarch64_memory_seal_keeps_bti_plt() {
    if !have(&["aarch64-linux-gnu-gcc", "aarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &["-O2", "-fPIC", "-mbranch-protection=bti"],
        "a.c",
        "extern int g(void);\nint f(void) { return g() + 1; }\n",
    );
    let lib = t.path("a.so");
    assert_success(&ld(&["-shared", "-z", "memory-seal"], &[&object], &lib));
    let notes = readelf_stdout(&["-n"], &lib);
    assert!(notes.contains("BTI"), "{notes}");
    let plt = tool_stdout("aarch64-linux-gnu-objdump", &["-d", "-j", ".plt"], &lib);
    let first = plt.lines().find(|l| l.trim_start().starts_with(|c: char| c.is_ascii_hexdigit()) && l.contains(":\t"));
    let first = first.expect(&plt);
    assert!(first.contains("d503245f"), "PLT does not start with bti c:\n{plt}");
}

/// PR ld/32846: a regression in GNU ld's archive walk for LTO links made
/// symbols defined by IR members of two archives go undefined when building
/// a shared library with `--no-undefined`.
/// Checks the link succeeds and exports every function.
#[test]
fn pr_32846_lto_archive_members_resolve_in_shared_link() {
    if !elf_x86_64_host() || !have(&["gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-fPIC", "-O2", "-flto", "-fno-fat-lto-objects"];
    let a = cc(&t, "gcc", &flags, "a.c", "extern void mkdir_p(void);\nvoid mkdir_parents(void) { mkdir_p(); }\n");
    let b = cc(&t, "gcc", &flags, "b.c", "void hash_new(void) {}\n");
    let c = cc(&t, "gcc", &flags, "c.c", "extern void hash_new(void);\nvoid kmod_new(void) { hash_new(); }\n");
    cc(
        &t,
        "gcc",
        &flags,
        "d.c",
        "extern void kmod_new(void);\nextern void mkdir_parents(void);\n\
         void do_lsmod(void) { kmod_new(); }\nvoid do_static_nodes(void) { mkdir_parents(); }\n",
    );
    cc(&t, "gcc", &flags, "e.c", "void mkdir_p(void) {}\n");
    checked(Command::new("gcc-ar").arg("rc").arg(t.path("liba.a")).args([&a, &b]));
    checked(Command::new("gcc-ar").arg("rc").arg(t.path("libb.a")).args([&a, &b, &c]));
    let out = driver(&t, "gcc")
        .args(["-shared", "-fPIC", "-O2", "-flto", "-fno-fat-lto-objects", "-Wl,--no-undefined"])
        .args(["d.o", "liba.a", "libb.a", "e.o", "-o", "pr32846.so"])
        .output()
        .unwrap();
    assert_success(&out);
    let dynsyms = nm(&["-D", "--defined-only"], &t.path("pr32846.so"));
    for name in ["do_lsmod", "do_static_nodes", "kmod_new", "hash_new", "mkdir_parents", "mkdir_p"] {
        assert!(b41_nm_value(&dynsyms, name).is_some(), "{name} not exported:\n{dynsyms}");
    }
}

/// PR ld/32870: an ARM ThinLTO link through the LLVM gold plugin with
/// `-plugin-opt=save-temps` crashed in elf32_arm_output_arch_local_syms on
/// the plugin's non-ARM dummy BFD.
/// Checks the link succeeds and the program runs.
#[test]
fn pr_32870_arm_thin_lto_with_save_temps() {
    if !clang_llvmgold_available() || !have(&["clang", "arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "main.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n");
    let out = driver(&t, "clang")
        .args(["-target", "arm-linux-gnueabihf", "-flto=thin", "-O2", "main.c", "-o", "m"])
        .arg("-Wl,-plugin-opt=save-temps")
        .output()
        .unwrap();
    assert_success(&out);
    let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &t.path("m"));
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hi\n");
}

/// PR ld/32896: the PT_TLS segment's p_offset and p_vaddr were not congruent
/// modulo p_align when an odd-sized section preceded `.tbss` in the TLS
/// PT_LOAD, breaking tools such as patchelf.
/// Checks p_offset % p_align == p_vaddr % p_align for PT_TLS.
#[test]
fn pr_32896_tls_segment_offset_congruent_with_vaddr() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "t.s",
        "\t.section .gcc_except_table,\"aw\",@progbits\n\t.align 4\n\t.ascii \"Odd number of chars\"\n\
         \t.section .tbss,\"awT\",@nobits\n\t.align 4\n\t.type xyz, @object\n\t.size xyz, 4\nxyz:\n\t.zero 4\n\
         \t.data\ndataval:\n\t.align 4\n\t.ascii \"x\"\n\t.text\n\t.global _start\n_start:\n\tret\n",
    );
    let exe = t.path("t");
    assert_success(&ld(&[], &[&object], &exe));
    let segments = readelf_stdout(&["-lW"], &exe);
    let tls = segments.lines().find(|l| l.trim_start().starts_with("TLS ")).expect(&segments);
    let fields: Vec<&str> = tls.split_whitespace().collect();
    let (offset, vaddr, align) = (b41_hex(fields[1]), b41_hex(fields[2]), b41_hex(fields[fields.len() - 1]));
    assert!(align > 0 && offset % align == vaddr % align, "{tls}");
}

/// PR ld/32942: GNU ld's PDB writer misread the version word of a CodeView
/// DEBUG_S_INLINEELINES subsection and failed to write the DBI stream.
/// Checks a PE link with `--pdb` keeps the inlinee line record and maps it
/// to the inlined function's ID.
#[test]
fn pr_32942_pdb_keeps_inlinee_lines() {
    if !have(&["clang", "llvm-pdbutil"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "clang",
        &["-target", "x86_64-w64-mingw32", "-g", "-gcodeview", "-O2"],
        "a.c",
        "static inline __attribute__((always_inline)) int sq(int x) { return x * x; }\n\
         int start(int y) { return sq(y) + 1; }\n",
    );
    let pdb = t.path("a.pdb");
    let pdb_arg = format!("--pdb={}", pdb.display());
    assert_success(&ld(&["-m", "i386pep", "-e", "start", &pdb_arg], &[&object], &t.path("a.exe")));
    let inlinees = tool_stdout("llvm-pdbutil", &["dump", "-il"], &pdb);
    let line = inlinees.lines().find(|l| l.trim_start().starts_with("0x") && l.contains("a.c")).expect(&inlinees);
    let id = line.split_whitespace().next().unwrap();
    let ids = tool_stdout("llvm-pdbutil", &["dump", "-ids"], &pdb);
    let mut lines = ids.lines().skip_while(|l| !l.trim_start().starts_with(&format!("{id} | LF_FUNC_ID")));
    lines.next().expect(&ids);
    assert!(lines.next().is_some_and(|l| l.contains("name = sq,")), "{id}:\n{ids}");
}

/// PR ld/32969: on s390x a GOT load (`lgrl`) of a COMDAT symbol was relaxed
/// to `larl` based on the discarded copy's alignment, though the kept copy
/// was at an odd address `larl` cannot reach.
/// Checks no `larl` targets an odd address, in both input orders.
#[test]
fn pr_32969_s390x_no_larl_to_misaligned_comdat_symbol() {
    if !have(&["s390x-linux-gnu-as", "s390x-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "s390x-linux-gnu-as",
        &["-m64"],
        "a.s",
        "\t.text\n\t.globl _start\n\t.type _start,@function\n_start:\n\tlgrl %r1,foo@GOTENT\n\
         \tlgrl %r1,bar@GOTENT\n\t.section .rodata,\"a\",@progbits\n\t.align 1\n\t.globl foo\n\
         \t.type foo,@object\nfoo:\n\t.byte 0xa\n\t.size foo, .-foo\n",
    );
    let comdat = |align: u32, byte: u32| {
        format!(
            "\t.text\nf{byte}:\n\tlgrl %r1,bar@GOTENT\n\t.section .rodata,\"aG\",@progbits,bar_group,comdat\n\
             \t.align {align}\n\t.globl bar\n\t.type bar,@object\nbar:\n\t.byte {byte}\n\t.size bar, .-bar\n"
        )
    };
    let b = gas(&t, "s390x-linux-gnu-as", &["-m64"], "b.s", &comdat(1, 11));
    let c = gas(&t, "s390x-linux-gnu-as", &["-m64"], "c.s", &comdat(2, 12));
    for (name, inputs) in [("abc", [&a, &b, &c]), ("acb", [&a, &c, &b])] {
        let exe = t.path(name);
        assert_success(&ld(&["-m", "elf64_s390"], &inputs.map(|p| p.as_path()), &exe));
        let text = tool_stdout("s390x-linux-gnu-objdump", &["-d", "-j", ".text"], &exe);
        for line in text.lines().filter(|l| l.contains("\tlarl\t")) {
            let target = line.rsplit(',').next().unwrap().split_whitespace().next().unwrap();
            assert_eq!(b41_hex(target) % 2, 0, "{name}: {line}\n{text}");
        }
        let syms = nm(&[], &exe);
        if name == "abc" {
            // The kept `bar` is the byte-aligned copy at an odd address.
            assert_eq!(b41_nm_value(&syms, "bar").unwrap() % 2, 1, "{syms}");
            assert!(!text.contains("<bar>"), "{text}");
        }
    }
}

/// PR ld/32991: older GNU ld relaxed `pushl main@GOT(%ebx)` (R_386_GOT32X)
/// as if it were an indirect call or jump, turning it into `jmp main`.
/// Checks the push still yields main's address at run time, and that the
/// PIE link does not produce a jump.
#[test]
fn pr_32991_i386_push_got32x_not_turned_into_jmp() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "c.s",
        ".text\n.globl _start\n_start:\n call 1f\n1: popl %ebx\n addl $_GLOBAL_OFFSET_TABLE_+[.-1b], %ebx\n\
         .byte 0xff, 0xb3\n .reloc ., R_386_GOT32X, main\n .long 0\n popl %ecx\n\
         leal main@GOTOFF(%ebx), %edx\n xorl %ebx, %ebx\n cmpl %edx, %ecx\n setne %bl\n movl $1, %eax\n\
         int $0x80\n.globl main\n.type main,@function\nmain: ret\n",
    );
    let exe = t.path("c");
    assert_success(&ld(&["-m", "elf_i386"], &[&object], &exe));
    let ran = run(&exe);
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    let pie = t.path("c-pie");
    assert_success(&ld(&["-m", "elf_i386", "-pie"], &[&object], &pie));
    let text = objdump(&["-d", "-j", ".text"], &pie);
    assert!(!text.contains("\tjmp "), "{text}");
}

/// PR ld/33131: GNU ld aborted on an SFrame FRE starting at the function's
/// end (from a `.cfi_restore_state` after the final `ret`), which GNU as
/// emits.
/// Checks such an object links into a shared library with an `.sframe`.
#[test]
fn pr_33131_sframe_fre_at_function_end() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b41_as_has_sframe(&t) {
        return;
    }
    let object = gas(
        &t,
        "as",
        &["--gsframe"],
        "w.s",
        " .text\n .globl f\n .type f,@function\nf:\n .cfi_startproc\n pushq %rbp\n .cfi_def_cfa_offset 16\n\
         .cfi_offset %rbp, -16\n movq %rsp, %rbp\n .cfi_def_cfa_register %rbp\n leave\n .cfi_remember_state\n\
         .cfi_def_cfa %rsp, 8\n .cfi_restore %rbp\n ret\n .cfi_restore_state\n .cfi_endproc\n .size f, .-f\n",
    );
    let lib = t.path("w.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    let sections = readelf_stdout(&["-SW"], &lib);
    assert!(sections.contains(" .sframe "), "{sections}");
}

/// PR ld/33141: s390x PIEs (and static PIEs) and `-Bsymbolic` shared
/// libraries kept symbolic R_390_64 relocations against locally defined
/// symbols instead of resolving them to R_390_RELATIVE.
/// Checks the only dynamic relocation is R_390_RELATIVE.
#[test]
fn pr_33141_s390x_pie_local_definition_is_relative() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "s390x-linux-gnu-as",
        &["-m64"],
        "a.s",
        "\t.text\n\t.global _start\n_start:\n\t.dc.a foo\n\t.data\n\t.globl foo\nfoo:\n\t.byte 0\n\
         \t.section .note.GNU-stack\n",
    );
    let b = gas(&t, "s390x-linux-gnu-as", &["-m64"], "b.s", "\t.data\n\t.dc.a foo\n\t.section .note.GNU-stack\n");
    let lib = t.path("b.so");
    assert_success(&ld(&["-m", "elf64_s390", "-shared"], &[&b], &lib));
    let cases: [(&str, Vec<&str>, Vec<&Path>); 3] = [
        ("pie", vec!["-pie", "-z", "notext"], vec![a.as_path(), lib.as_path()]),
        ("static-pie", vec!["-pie", "--no-dynamic-linker", "-z", "notext"], vec![a.as_path()]),
        ("symbolic.so", vec!["-shared", "-Bsymbolic", "-z", "notext"], vec![a.as_path()]),
    ];
    for (name, args, inputs) in cases {
        let out = t.path(name);
        let mut all = vec!["-m", "elf64_s390"];
        all.extend(args);
        assert_success(&ld(&all, &inputs, &out));
        let relocs = readelf_stdout(&["-rW"], &out);
        assert!(relocs.contains("R_390_RELATIVE"), "{name}:\n{relocs}");
        assert!(!relocs.contains("R_390_64"), "{name}:\n{relocs}");
    }
}

/// PR ld/33146: the `.gnu_object_only` section of a mixed LTO/non-LTO `-r`
/// link held the non-LTO objects' SFrame sections concatenated rather than
/// merged, so one table hid the other's FDEs and a later link asserted.
/// Checks the final program runs and, where the `-r` output carries
/// `.gnu_object_only`, its object holds one SFrame table with both FDEs.
#[test]
fn pr_33146_lto_relocatable_object_only_sframe() {
    if !elf_x86_64_host() || !have(&["objcopy"]) {
        return;
    }
    let t = TestDir::new();
    if !b41_as_has_sframe(&t) {
        return;
    }
    let main = "extern void foo(void);\nint main(void) { foo(); return 0; }\n";
    let a = cc(&t, "gcc", &["-flto", "-ffat-lto-objects"], "a.c", main);
    let b = cc(
        &t,
        "gcc",
        &["-O2", "-Wa,--gsframe"],
        "b.c",
        "#include <stdio.h>\nextern void bar(void);\nvoid foo(void) { bar(); printf(\"hello foo\\n\"); }\n",
    );
    let bar = "#include <stdio.h>\nvoid bar(void) { printf(\"hello bar\\n\"); }\n";
    let c = cc(&t, "gcc", &["-O2", "-Wa,--gsframe"], "c.c", bar);
    let partial = t.path("r.o");
    assert_success(&ld(&["-r"], &[&a, &b, &c], &partial));
    if readelf_stdout(&["-SW"], &partial).contains(".gnu_object_only") {
        let only = t.path("only.o");
        let dump = format!(".gnu_object_only={}", only.display());
        checked(Command::new("objcopy").arg("--dump-section").arg(&dump).arg(&partial).arg(t.path("scratch.o")));
        let sframe = readelf_stdout(&["--sframe"], &only);
        assert!(sframe.contains("Num FDEs: 2"), "{sframe}");
    }
    let out = driver(&t, "gcc").args(["-O2", "-flto", "-fuse-linker-plugin", "r.o", "-o", "x"]).output().unwrap();
    assert_success(&out);
    let ran = run(&t.path("x"));
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello bar\nhello foo\n");
}

/// PR ld/33223: ppc64 ld segfaulted while reporting an unknown relocation
/// (type 18, R_PPC_PLTREL24, which clang emitted for ppc64le).
/// Checks the link fails with an ordinary diagnostic naming the type.
#[test]
fn pr_33223_ppc64_unknown_relocation_diagnosed() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &[],
        "a.s",
        ".abiversion 2\n.text\n.globl _start\n_start:\n bl exit\n nop\n blr\n.globl exit\nexit: blr\n",
    );
    // Rewrite the R_PPC64_REL24 type byte to 18, as clang wrote it.
    let mut bytes = std::fs::read(&object).unwrap();
    let word = |d: &[u8], at: usize| u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) as usize;
    let shoff = word(&bytes, 0x28);
    let shnum = u16::from_le_bytes([bytes[0x3c], bytes[0x3d]]) as usize;
    let mut patched = 0;
    for index in 0..shnum {
        let header = shoff + index * 64;
        if u32::from_le_bytes(bytes[header + 4..header + 8].try_into().unwrap()) == 4 {
            let rela = word(&bytes, header + 24);
            assert_eq!(bytes[rela + 8], 10, "expected R_PPC64_REL24");
            bytes[rela + 8] = 18;
            patched += 1;
        }
    }
    assert_eq!(patched, 1);
    std::fs::write(&object, &bytes).unwrap();
    for args in [&["-m", "elf64lppc"][..], &["-m", "elf64lppc", "-shared"][..]] {
        let out = ld(args, &[&object], &t.path("out"));
        let stderr = rejected(&out);
        assert!(stderr.contains("18"), "{stderr}");
    }
}

/// PR ld/32789: a relocatable link of SFrame sections from several text
/// sections marked the merged table SFRAME_F_FDE_SORTED, though the FDE
/// order within an ELF object with multiple text sections is not by PC.
/// Checks the `-r` output's SFrame header does not claim sorted FDEs.
#[test]
fn pr_32789_relocatable_sframe_not_marked_sorted() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b41_as_has_sframe(&t) {
        return;
    }
    let a = cc(
        &t,
        "gcc",
        &["-O2", "-Wa,--gsframe"],
        "pr32789a.c",
        "static int a = 0;\nextern int bar(void);\n\
         __attribute__((section(\".text.init\"))) int foo_init(void) { return 10; }\n\
         void foo(void) { foo_init(); a++; bar(); }\n\
         __attribute__((section(\".text.exit\"))) void foo_exit(void) { foo(); }\n",
    );
    let b = cc(
        &t,
        "gcc",
        &["-O2", "-Wa,--gsframe"],
        "pr32789b.c",
        "static int bar_var = 2;\nint bar(void) { return 20; }\nvoid bar2(void) { bar_var++; bar(); }\n",
    );
    let out = t.path("r.o");
    assert_success(&ld(&["-r"], &[&a, &b], &out));
    let sframe = readelf_stdout(&["--sframe"], &out);
    let flags = sframe.lines().find(|l| l.trim_start().starts_with("Flags:")).expect(&sframe);
    assert!(!flags.contains("SFRAME_F_FDE_SORTED"), "{sframe}");
}

/// PR ld/32816: `-u SYM` did not make an `--as-needed` shared library that
/// defines SYM needed, unlike the archive case (fixed in GNU ld by making
/// `-u` symbols count as references; ld.lld drops the library too).
/// Checks the library gets a DT_NEEDED entry and its constructor runs, under
/// both personalities.
#[test]
fn pr_32816_undefined_option_marks_as_needed_library_needed() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "profiler.c",
        "#include <stdio.h>\nvoid ProfilerStart(const char *);\n\
         static __attribute__((constructor)) void startup(void) { ProfilerStart(\"p\"); }\n\
         void ProfilerStart(const char *f) { printf(\"start %s\\n\", f); }\n",
    );
    write(&t, "prog.c", "#include <stdio.h>\nint main(void) { puts(\"main\"); return 0; }\n");
    let lib = driver(&t, "gcc").args(["-shared", "-fPIC", "profiler.c", "-o", "libprofiler.so"]).output().unwrap();
    assert_success(&lib);
    bald_as(bald_as_ld(&t).as_path(), "ld.lld");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    for personality in ["bfd", "lld"] {
        let exe = t.path(&format!("prog-{personality}"));
        let out = driver(&t, "gcc")
            .arg(format!("-fuse-ld={personality}"))
            .args(["-Wl,--as-needed", "-Wl,-uProfilerStart", "prog.c", "-L.", "-lprofiler", rpath.as_str()])
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert_success(&out);
        let dynamic = readelf_stdout(&["-d"], &exe);
        assert!(dynamic.contains("[libprofiler.so]"), "{personality}: {dynamic}");
        let ran = run(&exe);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "start p\nmain\n", "{personality}");
    }
}

/// PR ld/32867: in `. = MAX(., SYM + N)` inside an output section, a SYM
/// assigned from `.` outside any section clause got the wrong value (the
/// section address was added twice), unlike the same symbol assigned inside
/// the preceding section.
/// Checks both forms pad `.padding` to the same end address.
#[test]
fn pr_32867_max_with_symbol_assigned_outside_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = " .section .text.foo,\"ax\",@progbits\n .global start\nstart:\n .dc.l 2025,411\n";
    let object = gas(&t, "as", &[], "twodcl.s", source);
    for end in ["END_INSIDE", "END_OUTSIDE"] {
        let script = t.path(&format!("{end}.t"));
        std::fs::write(
            &script,
            format!(
                "MIN_BLOCK_SIZE = 1024;\nSECTIONS\n{{\n  .text 0 : {{ *(.text.*) END_INSIDE = .; }}\n  \
                 END_OUTSIDE = .;\n  .padding : {{ . = MAX(., {end} + MIN_BLOCK_SIZE - 1); BYTE(0) }} = 0\n  \
                 THE_END = .;\n}}\n"
            ),
        )
        .unwrap();
        let exe = t.path(&format!("{end}.out"));
        let script_arg = format!("-T{}", script.display());
        assert_success(&ld(&[&script_arg], &[&object], &exe));
        let syms = nm(&[], &exe);
        assert_eq!(b41_nm_value(&syms, "END_OUTSIDE"), Some(8), "{syms}");
        assert_eq!(b41_nm_value(&syms, "END_INSIDE"), Some(8), "{syms}");
        assert_eq!(b41_nm_value(&syms, "THE_END"), Some(0x408), "{end}:\n{syms}");
    }
}

/// PR ld/32867 beyond MAX(): a symbol set from `.` between sections stays an
/// address inside the next section, plus or minus a number, under the
/// `ld.bfd`, `ld` and `ld.lld` personalities. GNU ld 2.42 adds `.b`'s start
/// a second time (`R` 0x2014, `.b` ending at 0x2021); ld.lld 18 gives these
/// values. Symbols set from literals still make `. = e` an offset.
#[test]
fn pr_32867_location_symbol_is_an_address_in_a_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = " .section .text.foo,\"ax\",@progbits\n .global start\nstart:\n .dc.l 2025,411\n";
    let object = gas(&t, "as", &[], "twodcl.s", source);
    let script = t.path("locations.t");
    std::fs::write(
        &script,
        "SIZE_A = 0x10;\nSIZE_B = 0x20;\nSECTIONS\n{\n  .text 0x1000 : { *(.text.*) }\n  LOC = .;\n  \
         .b : { . = LOC + 0x10; R = LOC + 4; BYTE(0) }\n  B_END = .;\n  \
         .c : { . = SIZE_A + SIZE_B; BYTE(0) }\n  C_END = .;\n  .d : { . = SIZE_A * 2; BYTE(0) }\n  D_END = .;\n}\n",
    )
    .unwrap();
    let script_arg = format!("-T{}", script.display());
    let drivers = t.path("drivers");
    std::fs::create_dir(&drivers).unwrap();
    for driver in ["ld.bfd", "ld", "ld.lld"] {
        // A plain link: `bald_as` would stage `ld` as the GNU launcher.
        let linker = drivers.join(driver);
        std::os::unix::fs::symlink(bald_test_support_base::bald_executable(), &linker).unwrap();
        let exe = t.path(&format!("{driver}.out"));
        let mut command = Command::new(&linker);
        command.arg("--no-fork");
        assert_success(&link_with(command, &[&script_arg], &[&object], &exe));
        let syms = nm(&[], &exe);
        for (symbol, value) in [("LOC", 0x1008), ("R", 0x100c), ("B_END", 0x1019), ("C_END", 0x104a), ("D_END", 0x106b)]
        {
            assert_eq!(b41_nm_value(&syms, symbol), Some(value), "{driver} {symbol}:\n{syms}");
        }
    }
}

/// PR ld/32854: with LTO and `--as-needed`, a shared library defining
/// `foo@@FOO` ahead of an archive defining `foo` lost to the archive member.
/// Checks the program binds to the shared library's definition.
#[test]
fn pr_32854_lto_prefers_default_versioned_shared_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    cc(&t, "gcc", &["-O2", "-flto"], "a.c", "extern int foo();\nint main() { return foo(); }\n");
    let body = "extern int printf(const char *, ...);\nint foo() {\n#ifdef SHARED\n  printf(\"PASS\\n\");\n  \
                return 0;\n#else\n  printf(\"FAIL\\n\");\n  return 1;\n#endif\n}\n";
    let shared = cc(&t, "gcc", &["-DSHARED", "-fPIC", "-O2"], "bs.c", body);
    let fixed = cc(&t, "gcc", &["-fPIC", "-O2"], "bst.c", body);
    write(&t, "lto-20.ver", "FOO { global: foo; };\n");
    let ver = format!("--version-script={}", t.path("lto-20.ver").display());
    assert_success(&ld(&["-shared", &ver], &[&shared], &t.path("liblto-20.so")));
    checked(Command::new("ar").arg("rc").arg(t.path("liblto-20_static.a")).arg(&fixed));
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, "gcc")
        .args(["-O2", "-flto", "-Wl,--as-needed", rpath.as_str(), "-o", "x"])
        .args(["a.o", "liblto-20.so", "liblto-20_static.a"])
        .arg("-Wl,--no-as-needed")
        .output()
        .unwrap();
    assert_success(&out);
    let ran = run(&t.path("x"));
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n");
    assert_eq!(ran.status.code(), Some(0));
}

/// PR ld/32983: with a weak undefined function referenced both from PIC
/// code (through the GOT) and from non-PIC code in a RISC-V
/// position-dependent executable, the two references disagreed once a
/// later library defined the function (test "Run pr19719 fun defined").
/// Checks both references see the same value with and without a definition.
#[test]
fn pr_32983_riscv_weak_undefined_function_consistent() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "riscv64-linux-gnu-gcc";
    write(
        &t,
        "main.c",
        "#include <stdio.h>\nextern int foo(void);\nextern int bar(void);\n\
         int main(void) { if (foo() == bar()) printf(\"PASS\\n\"); return 0; }\n",
    );
    write(&t, "bar.c", "extern int __attribute__((weak)) fun(void);\nint bar(void) { return &fun ? fun() : 0; }\n");
    write(&t, "foo.c", "extern int __attribute__((weak)) fun(void);\nint foo(void) { return &fun ? fun() : 0; }\n");
    write(&t, "fun.c", "int fun(void) { return 20; }\n");
    write(&t, "dummy.c", "int dummy;\n");
    let so = ["-shared", "-fPIC", "-Wl,-soname,libpr19719.so"];
    assert_success(&driver(&t, gcc).args(so).args(["fun.c", "-o", "libdef.so"]).output().unwrap());
    assert_success(&driver(&t, gcc).args(so).args(["dummy.c", "-o", "libpr19719.so"]).output().unwrap());
    assert_success(&driver(&t, gcc).args(["-fPIC", "-r", "-nostdlib", "foo.c", "-o", "foo.o"]).output().unwrap());
    let rpath = format!("-Wl,--no-as-needed,-rpath,{}", t.dir.path().display());
    let out = driver(&t, gcc)
        .args(["-no-pie", "-fno-PIE", rpath.as_str(), "main.c", "bar.c", "foo.o", "libpr19719.so", "-o", "x"])
        .output()
        .unwrap();
    assert_success(&out);
    let exe = t.path("x");
    let ran = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "fun undefined");
    std::fs::copy(t.path("libdef.so"), t.path("libpr19719.so")).unwrap();
    let ran = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "PASS\n", "fun defined");
}

/// PR ld/33180: on MinGW, auto-import needing `_pei386_runtime_relocator`
/// did not pull the archive member defining it (an object file worked).
/// Checks the link with the archive succeeds (x86-64 PE).
#[test]
fn pr_33180_pe_runtime_relocator_from_archive() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-ar"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "x86_64-w64-mingw32-gcc";
    let lib_obj = cc(&t, gcc, &[], "lib.c", "int var = 47;\n");
    let dll = t.path("lib.dll");
    assert_success(&ld(&["-m", "i386pep", "-shared", "-e", "0"], &[&lib_obj], &dll));
    let relocator = cc(
        &t,
        gcc,
        &[],
        "pseudo-reloc.c",
        "void _pei386_runtime_relocator(void) {}\n\
         void (*_pei386_runtime_relocator_ptr)(void) = _pei386_runtime_relocator;\n",
    );
    let archive = t.path("pseudo-reloc.a");
    checked(Command::new("x86_64-w64-mingw32-ar").arg("rcs").arg(&archive).arg(&relocator));
    let test = cc(
        &t,
        gcc,
        &[],
        "test.c",
        "extern int var;\nvoid (*_pei386_runtime_relocator_ptr)(void) __attribute__((common));\n\
         __attribute__((used)) int mainCRTStartup(void) {\n  if (_pei386_runtime_relocator_ptr)\n    \
         _pei386_runtime_relocator_ptr();\n  return var;\n}\n",
    );
    let exe = t.path("test.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "mainCRTStartup"], &[&test, &dll, &archive], &exe));
}

/// PR ld/33187: on MinGW, `--gc-sections` discarded the `.edata` section of
/// a dlltool export object given on the command line, so the executable
/// exported nothing.
/// Checks the export directory lists both functions (x86-64 PE).
#[test]
fn pr_33187_pe_gc_sections_keeps_export_table() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-dlltool", "x86_64-w64-mingw32-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "x86_64-w64-mingw32-gcc";
    let flags = ["-Os", "-ffunction-sections", "-fdata-sections"];
    let start_src = "extern int func1(void);\nint mainCRTStartup(void) { return func1(); }\n";
    let start = cc(&t, gcc, &flags, "start.c", start_src);
    let func1 = cc(&t, gcc, &flags, "func1.c", "int func1(void) { return 0; }\n");
    let func2 = cc(&t, gcc, &flags, "func2.c", "extern int func3(void);\nint func2(void) { return func3(); }\n");
    write(&t, "lib.def", "LIBRARY lib.dll\nEXPORTS\nfunc3\n");
    write(&t, "test.def", "NAME test.exe\nEXPORTS\nfunc1\nfunc2\n");
    let lib = t.path("lib.a");
    let exp = t.path("test.exp");
    let dlltool = "x86_64-w64-mingw32-dlltool";
    checked(Command::new(dlltool).arg("-d").arg(t.path("lib.def")).arg("--output-lib").arg(&lib));
    checked(Command::new(dlltool).arg("-d").arg(t.path("test.def")).arg("--output-exp").arg(&exp));
    let exe = t.path("test.exe");
    let inputs = [&start, &func1, &func2, &lib, &exp].map(|p| p.as_path());
    assert_success(&ld(&["-m", "i386pep", "--gc-sections", "-e", "mainCRTStartup"], &inputs, &exe));
    let headers = tool_stdout("x86_64-w64-mingw32-objdump", &["-p"], &exe);
    assert!(headers.contains("] func1") && headers.contains("] func2"), "{headers}");
}

/// PR ld/33236: in a two-stage RISC-V link, an aligned section assembled
/// with `.option norelax` (so without R_RISCV_ALIGN) after relaxable code
/// lost its alignment when the final link relaxed the earlier call.
/// Checks the `.balign 8` data is 8-byte aligned after `ld -r` and a final
/// link, as in a single-stage link.
#[test]
fn pr_33236_riscv_two_stage_link_keeps_norelax_alignment() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "a.s",
        ".globl _start\n_start:\n  call foo\n\n.section .text1,\"ax\"\n.globl foo\nfoo:\n ret\n",
    );
    let b = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "b.s",
        ".option push\n.option norelax\n.balign 8\n.globl b0\nb0:\n  .word 0x3a393837\n.option pop\n",
    );
    let single = t.path("ab");
    assert_success(&ld(&[], &[&a, &b], &single));
    let partial = t.path("ab.o");
    assert_success(&ld(&["-r"], &[&a, &b], &partial));
    let two_stage = t.path("ab.r");
    assert_success(&ld(&[], &[&partial], &two_stage));
    for exe in [&single, &two_stage] {
        let syms = nm(&[], exe);
        let b0 = b41_nm_value(&syms, "b0").expect(&syms);
        assert_eq!(b0 % 8, 0, "{}:\n{syms}", exe.display());
    }
}
