//! Batch b42: GNU ld PRs 33259-33489.

use super::*;

/// Does the host `as` accept `--gsframe`?
fn b42_as_has_sframe(t: &TestDir) -> bool {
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

/// PR ld/33263: AArch64 `-shared -Bsymbolic` with GOT references (-fno-plt)
/// to a global IFUNC hit a BFD assertion in elfnn-aarch64.c.
/// Checks the library links and both the call and the address resolve.
#[test]
fn pr_33263_aarch64_bsymbolic_ifunc_through_got() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &["-O2", "-fPIC", "-fno-plt"],
        "a.c",
        "static int impl(void) { return 42; }\nstatic void *resolve(void) { return (void *)impl; }\n\
         int shadow(void) __attribute__((ifunc(\"resolve\")));\n\
         int (*get(void))(void) { return shadow; }\nint call(void) { return shadow(); }\n",
    );
    let lib = t.path("liba.so");
    let out = driver(&t, "aarch64-linux-gnu-gcc")
        .args(["-shared", "-Wl,-Bsymbolic"])
        .arg(&object)
        .arg("-o")
        .arg(&lib)
        .output();
    assert_success(&out.unwrap());
    write(
        &t,
        "m.c",
        "int call(void); int (*get(void))(void);\nint main(void) { return call() == 42 && get()() == 42 ? 0 : 1; }\n",
    );
    let exe = t.path("m");
    let out = driver(&t, "aarch64-linux-gnu-gcc")
        .arg("m.c")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert!(result.status.success(), "{result:?}");
}

/// PR ld/33265: a linker script that (directly, through `./` spellings, or
/// via a cycle of scripts) includes itself made ld recurse forever.
/// Checks each form is a clean error.
#[test]
fn pr_33265_recursively_included_linker_script_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let start = gas(&t, "as", &[], "start.s", ".globl _start\n_start: ret\n");
    write(&t, "libpr33265-1.a", "GROUP ( libpr33265-1.a )\n");
    write(&t, "libpr33265-2.a", "GROUP ( ./././././/libpr33265-2.a )\n");
    write(&t, "libpr33265-3a.a", "GROUP ( ./././././/libpr33265-3b.a )\n");
    write(&t, "libpr33265-3b.a", "GROUP ( ./././././/libpr33265-3c.a )\n");
    write(&t, "libpr33265-3c.a", "GROUP ( libpr33265-3a.a )\n");
    write(&t, "libfoo.so", "GROUP ( ./libfoo.so )\n");
    let dir = format!("-L{}", t.dir.path().display());
    for lib in ["-lpr33265-1", "-lpr33265-2", "-lpr33265-3a"] {
        rejected(&ld(&["-r", "--whole-archive", &dir, lib], &[&start], &t.path("r.o")));
    }
    rejected(&ld(&[&dir, "-lfoo"], &[&start], &t.path("exe")));
}

/// PR ld/33291: merging `.rodata.cst8` and `.rodata.cst1` into `.rodata`
/// gave the output section the entity size 8 although its size (9) is no
/// multiple of it, which eu-strip rejects.
/// Checks the mixed output section's sh_entsize is 0.
#[test]
fn pr_33291_mixed_merge_sections_get_no_entity_size() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".globl foo\n.section .rodata.cst8,\"aM\",@progbits,8\n.p2align 3\n.type foo,@object\n.size foo,8\n\
         foo: .quad 131073\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let b = gas(
        &t,
        "as",
        &[],
        "b.s",
        ".globl bar\n.section .rodata.cst1,\"aM\",@progbits,1\n.type bar,@object\n.size bar,1\nbar: .byte 1\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("lib.so");
    assert_success(&ld(&["-shared"], &[&a, &b], &lib));
    let sections = readelf_stdout(&["-SW"], &lib);
    let rodata = sections.lines().find(|line| line.contains(" .rodata ")).expect("no .rodata");
    let fields: Vec<&str> = rodata.split(']').nth(1).unwrap().split_whitespace().collect();
    // Name Type Address Off Size ES ...
    assert_eq!(fields[5], "00", "{rodata}");
}

/// PR ld/33292: `-z noindirect-extern-access` removed the indirect external
/// access bit but left an empty GNU_PROPERTY_1_NEEDED in the output note.
/// Checks no `1_needed` property is written.
#[test]
fn pr_33292_empty_1_needed_property_is_pruned() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64", "-mx86-used-note=yes"],
        "a.s",
        ".section .note.gnu.property,\"a\"\n.p2align 3\n.long 1f - 0f\n.long 5f - 2f\n.long 5\n0: .asciz \"GNU\"\n1:\n\
         .p2align 3\n2: .long 0xb0008000\n.long 4f - 3f\n3: .long 0x1\n4:\n.p2align 3\n5:\n\
         .text\n.globl foo\n.type foo,@function\nfoo: ret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("lib.so");
    assert_success(&ld(&["-shared", "-z", "noindirect-extern-access"], &[&object], &lib));
    let notes = readelf_stdout(&["-nW"], &lib);
    assert!(!notes.contains("1_needed"), "{notes}");
}

/// PR ld/33314: ARM GNU2 TLS descriptors for two hidden local-dynamic
/// thread-locals in a shared library got the same (zero) addend, so both
/// variables shared one address (CPython and mesa crashed).
/// Checks the two variables have distinct addresses at run time.
#[test]
fn pr_33314_arm_tls_descriptors_keep_distinct_offsets() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-Og", "-mtls-dialect=gnu2", "-fpic", "-fdata-sections"],
        "aux.c",
        "__attribute__((visibility(\"hidden\"),tls_model(\"local-dynamic\"))) __thread int a, b;\n\
         int *f(void) { return &a; }\nint *g(void) { return &b; }\n",
    );
    let lib = t.path("libaux.so");
    let out =
        driver(&t, "arm-linux-gnueabihf-gcc").args(["-shared", "-Wl,-z,now"]).arg(&object).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    write(&t, "main.c", "int *f(void); int *g(void);\nint main(void) { return f() != g() ? 0 : 1; }\n");
    let exe = t.path("main");
    let out = driver(&t, "arm-linux-gnueabihf-gcc")
        .arg("main.c")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert!(result.status.success(), "f() and g() returned the same address: {result:?}");
}

/// PR ld/33369: i386's lazy `.plt` recorded an `sh_entsize` of 4 though
/// each entry is 16 bytes, so tools stepping through it by entry size
/// misread it.
/// Checks the `.plt` of an i386 shared library has entry size 16, in each
/// personality, with and without IBT's second PLT.
#[test]
fn pr_33369_i386_plt_entry_size_is_sixteen() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "p.s", ".text\n.globl f\nf: call foo@PLT\n ret\n");
    let lld = bald_as(t.dir.path(), "ld.lld");
    for name in ["gnu", "lld"] {
        for ibt in [false, true] {
            let linker = if name == "gnu" { gnu() } else { Command::new(&lld) };
            let out = t.path(&format!("{name}{ibt}.so"));
            let mut args = vec!["-m", "elf_i386", "-shared"];
            if ibt {
                args.extend(["-z", "ibtplt"]);
            }
            assert_success(&link_with(linker, &args, &[&object], &out));
            let headers = readelf_ok(&["-SW"], &out);
            for line in headers.lines().filter(|l| l.contains(" .plt")) {
                let fields: Vec<&str> = line.split_once(']').unwrap().1.split_whitespace().collect();
                assert_eq!(fields[5], "10", "{name} ibt={ibt}: {line}\n{headers}");
            }
        }
    }
}

/// PR ld/33386: a Thumb `-pie` link whose script places `.dynsym`/`.dynstr`/
/// `.hash` inside `.text` overwrote the low byte of the first instruction.
/// Checks `movs r0, #42` survives at the start of `.text`.
#[test]
fn pr_33386_arm_thumb_pie_keeps_first_instruction() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &["-mcpu=cortex-m33"],
        "t.s",
        ".syntax unified\n.thumb\n.text\n.globl answer\n.type answer,%function\n.thumb_func\n\
         answer:\nmovs r0, #42\nbx lr\n.size answer, .-answer\n",
    );
    write(
        &t,
        "l.ld",
        "OUTPUT_ARCH(arm)\nENTRY(answer)\nPHDRS {\n  rx PT_LOAD FLAGS(5);\n  rw PT_LOAD FLAGS(6);\n\
         dyn PT_DYNAMIC FLAGS(6);\n}\nSECTIONS\n{\n  . = 0;\n\
         .text : { *(.text .text.*) *(.rodata .rodata.*) *(.dynsym) *(.dynstr) *(.hash) } :rx\n\
         . = ALIGN(4);\n  .rel.dyn : { *(.rel.dyn) *(.rel.*) } :rx\n  . = ALIGN(4);\n\
         .data : { *(.data .data.*) } :rw\n  .dynamic : { *(.dynamic) } :dyn :rw\n\
         .got : { *(.got .got.* .got.plt) } :rw\n  .bss (NOLOAD) : { *(.bss .bss.* COMMON) } :rw\n\
         /DISCARD/ : { *(.ARM.exidx*) *(.comment*) }\n}\n",
    );
    let script = t.path("l.ld");
    let exe = t.path("main.elf");
    let out = ld(&["-m", "armelf_linux_eabi", "-T", script.to_str().unwrap(), "-pie"], &[&object], &exe);
    assert_success(&out);
    let dump = objdump(&["-s", "-j", ".text"], &exe);
    let first = dump.lines().find(|line| line.starts_with(" 0000 ")).expect("no .text contents");
    assert!(first.starts_with(" 0000 2a207047"), "first instruction corrupted:\n{dump}");
}

/// PR ld/33401: `ld -r` leaves R_X86_64_NONE relocations (for a discarded
/// COMDAT copy) among the `.rela.sframe` relocations; linking that object
/// again hit an assertion in elf-sframe.c.
/// Checks a second `-r` and a final link succeed, the program runs, and no
/// SFrame FDE is left at address 0 or duplicated.
#[test]
fn pr_33401_sframe_with_none_relocations_relinks() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b42_as_has_sframe(&t) {
        return;
    }
    let twice = ".section .text.twice,\"axG\",@progbits,twice,comdat\n.weak twice\n.type twice,@function\n\
                 twice:\n.cfi_startproc\nleal (%rdi,%rdi), %eax\nret\n.cfi_endproc\n";
    let a = gas(
        &t,
        "as",
        &["--gsframe"],
        "a.s",
        &format!(
            "{twice}.text\n.globl fa\n.type fa,@function\nfa:\n.cfi_startproc\ncall twice\naddl $1, %eax\nret\n\
             .cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n"
        ),
    );
    let b = gas(
        &t,
        "as",
        &["--gsframe"],
        "b.s",
        &format!(
            "{twice}.text\n.globl main\n.type main,@function\nmain:\n.cfi_startproc\nsubq $8, %rsp\n\
             .cfi_def_cfa_offset 16\nmovl $20, %edi\ncall fa\nsubl $41, %eax\naddq $8, %rsp\n\
             .cfi_def_cfa_offset 8\nret\n.cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n"
        ),
    );
    let merged = t.path("merged.o");
    assert_success(&ld(&["-r"], &[&a, &b], &merged));
    let again = t.path("again.o");
    assert_success(&ld(&["-r"], &[&merged], &again));
    for (input, name) in [(&merged, "m1"), (&again, "m2")] {
        let exe = t.path(name);
        let out = driver(&t, "gcc").arg(input).arg("-o").arg(&exe).output();
        assert_success(&out.unwrap());
        let status = run(&exe);
        assert!(status.status.success(), "{status:?}");
        let sframe = readelf_stdout(&["--sframe"], &exe);
        let pcs: Vec<&str> = sframe
            .lines()
            .filter_map(|line| line.split("pc = ").nth(1))
            .map(|rest| rest.split(',').next().unwrap())
            .collect();
        assert!(!pcs.is_empty(), "{sframe}");
        assert!(!pcs.contains(&"0x0"), "FDE for a discarded function:\n{sframe}");
        let mut unique = pcs.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), pcs.len(), "duplicate FDEs:\n{sframe}");
    }
}

/// PR ld/33409: with GNU_PROPERTY_1_NEEDED_INDIRECT_EXTERN_ACCESS on the
/// output, a direct reference to a shared library's weak alias (`array` for
/// `__array`) lost its copy relocation and became a text relocation, so a
/// `-z text` link failed.
/// Checks the link succeeds and the program reads the library's data.
#[test]
fn pr_33409_weak_alias_copy_with_indirect_extern_access() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = cc(
        &t,
        "gcc",
        &["-O2", "-mdirect-extern-access"],
        "a.c",
        "#include <stdio.h>\nextern char *array[];\nchar **foo(void) { return array; }\nextern void bar(void);\n\
         int main(void) { char **p = foo(); bar(); printf(\"%s\\n\", p[0]); return 0; }\n",
    );
    let c = cc(&t, "gcc", &["-O2", "-mno-direct-extern-access"], "c.c", "void bar(void) {}\n");
    write(
        &t,
        "b.c",
        "char *__array[] = { \"PASS\", 0 };\n\
         extern __typeof(__array) array __attribute__((weak, alias(\"__array\")));\nvoid bar(void) {}\n",
    );
    let lib = t.path("libb.so");
    let out = driver(&t, "gcc").args(["-shared", "-fPIC", "b.c", "-o"]).arg(&lib).output();
    assert_success(&out.unwrap());
    let exe = t.path("main");
    let out = driver(&t, "gcc")
        .arg("-Wl,-z,text")
        .arg(&c)
        .arg(&a)
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let status = run(&exe);
    assert!(status.status.success(), "{status:?}");
    assert_eq!(String::from_utf8_lossy(&status.stdout), "PASS\n");
}

/// PR ld/33427: LoongArch local-exec TLS relocations in a static PIE
/// (`-static -pie --no-dynamic-linker -z pack-relative-relocs`) hit an
/// assertion in elfnn-loongarch.c.
/// Checks the link succeeds and both LE sequences get the TP offset 8.
#[test]
fn pr_33427_loongarch_local_exec_tls_in_static_pie() {
    if !have(&["loongarch64-linux-gnu-as", "loongarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "loongarch64-linux-gnu-as",
        &[],
        "t.s",
        ".section .tdata,\"awT\",@progbits\n.p2align 3\na: .dword 1\n.globl x\nx: .word 0x1234\n\
         .text\n.globl _start\n_start:\nlu12i.w $a0, %le_hi20(x)\nori $a0, $a0, %le_lo12(x)\nadd.d $a0, $a0, $tp\n\
         lu12i.w $a1, %le_hi20_r(x)\nadd.d $a1, $a1, $tp, %le_add_r(x)\naddi.d $a1, $a1, %le_lo12_r(x)\nret\n\
         .data\n.p2align 3\np: .dword p\n",
    );
    let exe = t.path("t");
    let args = ["-m", "elf64loongarch", "-static", "-pie", "--no-dynamic-linker", "-z", "pack-relative-relocs"];
    assert_success(&ld(&args, &[&object], &exe));
    let text = Command::new("loongarch64-linux-gnu-objdump").arg("-d").arg(&exe).output().unwrap();
    let text: String = String::from_utf8_lossy(&text.stdout).split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(text.contains("ori $a0, $a0, 0x8"), "{text}");
    assert!(text.contains("addi.d $a1, $tp, 8") || text.contains("addi.d $a1, $a1, 8"), "{text}");
}

/// PR ld/33489: ARM `-r` attached the EXIDX_CANTUNWIND entry for a text
/// section without unwind info to an unrelated section's `.ARM.exidx`.
/// Checks the `-r` output's exidx relocations only name their own text
/// section and the final link marks the function without unwind info as
/// cantunwind.
#[test]
fn pr_33489_arm_exidx_cantunwind_after_relocatable_link() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "w.s",
        ".text\n.global _start\n.fnstart\n_start:\nb foo\n.fnend\n\
         .section .text.foo,\"ax\",%progbits\n.fnstart\nfoo:\nbx lr\n.fnend\n\
         .section .text.bar,\"ax\",%progbits\n.global bar\n.type bar, %function\nbar:\nbx lr\n",
    );
    let personality = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "p.s",
        ".text\n.globl __aeabi_unwind_cpp_pr0\n__aeabi_unwind_cpp_pr0: bx lr\n\
         .section .text.zzz,\"ax\",%progbits\n.globl after\n.fnstart\nafter: bx lr\n.fnend\n",
    );
    let merged = t.path("r.o");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-r"], &[&object], &merged));
    let relocs = readelf_stdout(&["-rW"], &merged);
    let mut section = String::new();
    for line in relocs.lines() {
        if let Some(rest) = line.strip_prefix("Relocation section '") {
            section = rest.split('\'').next().unwrap().to_owned();
        } else if section.starts_with(".rel.ARM.exidx") && line.contains("R_ARM_PREL31") {
            let target = section.trim_start_matches(".rel.ARM.exidx");
            let target = if target.is_empty() { ".text" } else { target };
            assert!(line.trim_end().ends_with(target), "{section} names another section: {line}\n{relocs}");
        }
    }
    let exe = t.path("e");
    assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&merged, &personality], &exe));
    let unwind = readelf_stdout(&["-u"], &exe);
    assert!(
        unwind.lines().any(|line| line.contains("<bar>:") && line.contains("cantunwind")),
        "bar is not marked cantunwind:\n{unwind}"
    );
}

/// PR ld/33260: a pointer in writable data to a protected symbol defined in
/// the shared library itself got a symbolic R_X86_64_64 instead of a
/// R_X86_64_RELATIVE, though the symbol cannot be interposed.
/// Checks every dynamic relocation is relative (and a GOT load needs none).
#[test]
#[ignore = "Deliberate choice (GNU ld PR 33260): pointers to protected symbols defined in a library get symbolic R_X86_64_64 instead of RELATIVE"]
fn pr_33260_protected_definition_gets_relative_relocation() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let data = gas(
        &t,
        "as",
        &["--64", "-mrelax-relocations=yes"],
        "a.s",
        ".text\n.globl my_func\n.protected my_func\n.type my_func,@function\nmy_func: ret\n\
         .globl f\n.type f,@function\nf: leaq vtable(%rip), %rax\nret\n\
         .section .data.rel,\"aw\"\n.align 16\nvtable: .quad my_func\n.quad my_data\n\
         .bss\n.globl my_data\n.protected my_data\n.type my_data,@object\n.size my_data,4\nmy_data: .zero 4\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("a.so");
    assert_success(&ld(&["-shared"], &[&data], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    let types = b42_reloc_types(&relocs, ".rela.dyn");
    assert_eq!(types, ["R_X86_64_RELATIVE", "R_X86_64_RELATIVE"], "{relocs}");

    let got = gas(
        &t,
        "as",
        &["--64", "-mrelax-relocations=yes"],
        "b.s",
        ".text\n.globl my_func\n.type my_func,@function\nmy_func: movq my_data@GOTPCREL(%rip), %rax\nret\n\
         .bss\n.globl my_data\n.protected my_data\n.type my_data,@object\n.size my_data,4\nmy_data: .zero 4\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("b.so");
    assert_success(&ld(&["-shared"], &[&got], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(relocs.contains("There are no relocations"), "{relocs}");
}
/// PR ld/33408: local-exec R_X86_64_TPOFF32 in a shared library was refused
/// with "recompile with -fPIC", which cannot help (the code already is PIC).
/// Checks the refusal is clean and does not suggest -fPIC.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 33408): local-exec TLS refusal in -shared still says \"recompile with -fPIC\" for already-PIC code"]
fn pr_33408_local_exec_in_shared_object_does_not_suggest_fpic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "a.s",
        ".text\n.globl func\n.type func,@function\nfunc:\nmovq %fs:0, %rax\naddq $foo@tpoff, %rax\nret\n\
         .section .tbss,\"awT\",@nobits\n.align 4\n.globl foo\n.type foo,@object\n.size foo,4\nfoo: .zero 4\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let stderr = rejected(&ld(&["-shared"], &[&object], &t.path("lib.so")));
    assert!(stderr.contains("R_X86_64_TPOFF32"), "{stderr}");
    assert!(!stderr.contains("-fPIC"), "misleading advice: {stderr}");
}

/// The relocation type names in `readelf -rW` output for the section `name`.
fn b42_reloc_types(relocs: &str, name: &str) -> Vec<String> {
    let header = format!("Relocation section '{name}'");
    let mut types = Vec::new();
    let mut inside = false;
    for line in relocs.lines() {
        if line.starts_with("Relocation section") {
            inside = line.starts_with(&header);
            continue;
        }
        let fields: Vec<&str> = line.split_whitespace().collect();
        if inside && fields.len() >= 3 && fields[2].starts_with("R_") {
            types.push(fields[2].to_owned());
        }
    }
    types
}
