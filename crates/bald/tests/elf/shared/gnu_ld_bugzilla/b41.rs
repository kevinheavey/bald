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
