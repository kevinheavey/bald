//! Batch b01: GNU ld PRs 42-354.

use super::*;

/// Value of the `.symtab` symbol `name` in `readelf -sW` output.
fn b01_symbol(symbols: &str, name: &str) -> u64 {
    let fields: Vec<_> = symbols
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|f| f.len() >= 8 && f[7] == name)
        .unwrap_or_else(|| panic!("no {name} in:\n{symbols}"));
    u64::from_str_radix(fields[1], 16).unwrap()
}

/// `(address, file offset)` of section `name` in `readelf -SW` output.
fn b01_section(sections: &str, name: &str) -> (u64, usize) {
    let line = sections
        .lines()
        .filter_map(|l| l.split_once(']').map(|(_, rest)| rest))
        .find(|rest| rest.split_whitespace().next() == Some(name))
        .unwrap_or_else(|| panic!("no {name} in:\n{sections}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    (u64::from_str_radix(fields[2], 16).unwrap(), usize::from_str_radix(fields[3], 16).unwrap())
}

/// PR ld/44: with stabs debug info, reporting a NOCROSSREFS violation hit
/// an assertion in BFD's stabs code instead of printing the diagnostic.
/// Checks the link fails with an ordinary diagnostic that names the symbol.
#[test]
fn pr_44_nocrossrefs_violation_with_stabs_is_a_clean_error() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "cross3.s",
        "\t.stabs \"cross3.c\",100,0,0,.Ltext0\n\t.text\n.Ltext0:\n\
         \t.stabs \"foo:F(0,1)\",36,0,0,foo\n\t.globl foo\nfoo:\n\t.stabn 68,0,7,.LM1-foo\n.LM1:\n\
         \tmovl i(%rip), %eax\n\tret\n\t.stabs \"\",36,0,0,.Lend-foo\n.Lend:\n\
         \t.data\n\t.globl i\ni:\t.long 4\n\t.text\n\t.stabs \"\",100,0,0,.Letext\n.Letext:\n",
    );
    assert!(readelf_stdout(&["-SW"], &object).contains(".stab"));
    let script = t.path("cross2.t");
    std::fs::write(
        &script,
        "NOCROSSREFS ( .text .data )\nSECTIONS\n{\n  .text : { *(.text) }\n  .data : { *(.data) }\n}\n",
    )
    .unwrap();
    let out = ld(&["-T", script.to_str().unwrap()], &[&object], &t.path("cross2"));
    let stderr = rejected(&out);
    assert!(stderr.contains("`i'") || stderr.contains("`i`"), "{stderr}");
}

/// PR ld/48: statically linking sparc PIC code made ld abort in
/// `relocate_section`. Checks `-fPIC` and `-fpic` sparc64 objects link
/// `-static` and run correctly under qemu.
#[test]
fn pr_48_sparc64_static_link_of_pic_code_runs() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    for pic in ["-fPIC", "-fpic"] {
        let object = cc(
            &t,
            "sparc64-linux-gnu-gcc",
            &[pic, "-O2"],
            "pic.c",
            "#include <stdio.h>\nint foo = 5;\nstatic int bar = 7;\nint get_bar (void) { return bar; }\n\
             int *ptr = &foo;\n\
             int main (void) { printf (\"%d %d %d\\n\", foo, get_bar (), *ptr); return 0; }\n",
        );
        let exe = t.path("static-pic");
        assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &["-static"], &[&object], &exe));
        let out = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "5 7 5\n", "{pic}: {out:?}");
    }
}

/// PR ld/50: building a sparc64 shared library that references hidden weak
/// undefined symbols through the GOT tripped an assertion.
/// Checks the library links and both symbols resolve to null at run time.
#[test]
fn pr_50_sparc64_shared_hidden_weak_undefined_resolves_to_null() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let dir = t.dir.path().to_str().unwrap().to_owned();
    let main = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O2"],
        "main.c",
        "#include <stdio.h>\nint check (void);\nint main (void) { printf (\"%d\\n\", check ()); return 0; }\n",
    );
    for pic in ["-fPIC", "-fpic"] {
        let object = cc(
            &t,
            "sparc64-linux-gnu-gcc",
            &[pic, "-O2"],
            "sh.c",
            "#pragma weak hidden_var\nextern int hidden_var __attribute__((visibility(\"hidden\")));\n\
             #pragma weak hidden_func\nextern int hidden_func (void) __attribute__((visibility(\"hidden\")));\n\
             int check (void) { return (&hidden_var == 0) + 2 * (hidden_func == 0); }\n",
        );
        let lib = t.path("libsh.so");
        assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &["-shared"], &[&object], &lib));
        let exe = t.path("vsb");
        let rpath = format!("-Wl,-rpath,{dir}");
        assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &[&rpath], &[&main, &lib], &exe));
        let out = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "3\n", "{pic}: {out:?}");
    }
}

/// PR ld/51: `--wrap=malloc` did not work on ppc64 (ELFv1, function
/// descriptors). Checks the wrapper is called and `__real_malloc` reaches
/// libc's malloc at run time. (Pre-2.20 dot-symbol calls, which the
/// original report used, are deliberately unsupported.)
#[test]
fn pr_51_ppc64_elfv1_wrap_malloc_calls_wrapper_and_real() {
    if !have(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64-linux-gnu-gcc",
        &["-O1"],
        "wrap.c",
        "#include <stdio.h>\n#include <stdlib.h>\nextern __typeof (malloc) __real_malloc;\n\
         void *__wrap_malloc (size_t n) { printf (\"malloc called with %zu\\n\", n); return __real_malloc (n); }\n\
         int main (void) { return malloc (100) == 0; }\n",
    );
    let exe = t.path("wrap");
    assert_success(&link_with(driver(&t, "powerpc64-linux-gnu-gcc"), &["-Wl,--wrap=malloc"], &[&object], &exe));
    let out = qemu_run("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", &exe);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "malloc called with 100\n", "{out:?}");
}

/// PR ld/91: ld dropped N_EXCL stabs that were already present in an input
/// file (e.g. the output of an earlier `ld -r`).
/// Checks an N_EXCL stab survives `ld -r` and a final link unchanged.
#[test]
fn pr_91_existing_n_excl_stab_survives_relinking() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "excl.s",
        "\t.stabs \"a.c\",100,0,0,.Ltext0\n\t.text\n.Ltext0:\n\t.stabs \"inc.h\",0x82,0,0,0\n\
         \t.stabs \"int:t(1,1)=r(1,1);0;-1;\",128,0,0,0\n\t.stabs \"\",0xa2,0,0,0\n\
         \t.stabs \"other.h\",0xc2,0,0,4321\n\t.globl _start\n_start:\tret\n",
    );
    let partial = t.path("partial.o");
    assert_success(&ld(&["-r"], &[&object], &partial));
    let exe = t.path("excl");
    assert_success(&ld(&[], &[&partial], &exe));
    for file in [&partial, &exe] {
        let stabs = objdump(&["-G"], file);
        let excl = stabs.lines().find(|l| l.split_whitespace().nth(1) == Some("EXCL"));
        let excl = excl.unwrap_or_else(|| panic!("N_EXCL stab dropped:\n{stabs}"));
        assert!(excl.contains("00000000000010e1") && excl.ends_with("other.h"), "{stabs}");
    }
}

/// PR ld/113: ld crashed when a weak undefined symbol of a shared library
/// was defined, with a different size, by the version of the dependency
/// linked into the executable.
/// Checks the executable links and the weak call reaches the definition.
#[test]
fn pr_113_weak_undefined_resolved_by_differently_sized_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    for sub in ["one", "two"] {
        std::fs::create_dir_all(t.path(sub)).unwrap();
    }
    write(&t, "bar.c", "#include <stdio.h>\nvoid bar (void) { printf (\"Hello\\n\"); }\n");
    write(&t, "foo.c", "#pragma weak bar\nextern void bar (void);\nvoid foo (void) { bar (); }\n");
    write(&t, "main.c", "extern void foo (void);\nint main (void) { foo (); return 0; }\n");
    let gcc = |args: &[&str]| {
        let mut command = driver(&t, "gcc");
        assert_success(&command.arg("-Wl,--no-as-needed").args(args).output().unwrap());
    };
    let soname = "-Wl,--soname,libbar.so";
    gcc(&["-fPIC", "-O2", "-shared", "-o", "one/libbar.so", "bar.c", soname]);
    gcc(&["-fPIC", "-O0", "-shared", "-o", "two/libbar.so", "bar.c", soname]);
    let size = |lib: &str| {
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path(lib));
        let line = symbols.lines().find(|l| l.ends_with(" bar")).unwrap_or_else(|| panic!("{symbols}"));
        line.split_whitespace().nth(2).unwrap().to_owned()
    };
    assert_ne!(size("one/libbar.so"), size("two/libbar.so"));
    gcc(&["-fPIC", "-shared", "-o", "libfoo.so", "foo.c", "one/libbar.so"]);
    gcc(&["-o", "foo", "main.c", "libfoo.so", "two/libbar.so"]);
    let dir = t.dir.path();
    let out = run_with_library_path(&t.path("foo"), format!("{}:{}", dir.display(), dir.join("two").display()));
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "Hello\n");
}

/// PR ld/159: an i386 `-shared -z relro` link with TLS and relro data
/// failed with "Not enough room for program headers".
/// Checks the library links and has valid PT_TLS and PT_GNU_RELRO headers.
#[test]
fn pr_159_i386_shared_relro_tls_has_room_for_program_headers() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "relro.s",
        "\t.text\n\t.globl get\n\t.type get,@function\nget:\tcall __i686.get_pc_thunk.bx\n\
         \taddl $_GLOBAL_OFFSET_TABLE_, %ebx\n\tmovl %gs:0, %eax\n\taddl tv@gotntpoff(%ebx), %eax\n\
         \tmovl ptr@GOTOFF(%ebx), %eax\n\tret\n\
         \t.section .gnu.linkonce.t.__i686.get_pc_thunk.bx,\"ax\",@progbits\n\
         \t.globl __i686.get_pc_thunk.bx\n\t.hidden __i686.get_pc_thunk.bx\n\
         __i686.get_pc_thunk.bx:\n\tmovl (%esp), %ebx\n\tret\n\
         \t.section .tbss,\"awT\",@nobits\n\t.p2align 12\ntv:\t.zero 4096\n\
         \t.bss\n\t.p2align 12\nbuf:\t.zero 4096\n\
         \t.section .data.rel.local,\"aw\"\nptr:\t.long buf\n\t.section .data.rel,\"aw\"\n\t.long get\n\
         \t.section .ctors,\"aw\"\n\t.long get\n\t.section .dtors,\"aw\"\n\t.long get\n\
         \t.section .jcr,\"aw\"\n\t.long 0\n\t.section .rodata\n\t.long 1, 2\n",
    );
    let lib = t.path("librelro.so");
    assert_success(&ld(&["-m", "elf_i386", "-shared", "-z", "relro"], &[&object], &lib));
    let out = Command::new("readelf").args(["-lW"]).arg(&lib).output().unwrap();
    let headers = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
    for kind in [" TLS ", " GNU_RELRO ", " DYNAMIC "] {
        assert!(headers.contains(kind), "{kind}:\n{headers}");
    }
}

/// PR ld/161: `ld -r` of a `.gnu.linkonce.t.X` section and a comdat group
/// named X reported a multiple definition of the symbol they both define.
/// Checks `ld -r` succeeds in both orders, keeping one definition.
#[test]
fn pr_161_linkonce_and_comdat_group_of_same_name_combine_in_ld_r() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let body = ".globl __i686.get_pc_thunk.bx\n\t.hidden __i686.get_pc_thunk.bx\n\
                \t.type __i686.get_pc_thunk.bx,@function\n__i686.get_pc_thunk.bx:\n\tmovl (%esp), %ebx\n\tret\n";
    let x = gas(
        &t,
        "as",
        &["--32"],
        "x.s",
        &format!("\t.section .gnu.linkonce.t.__i686.get_pc_thunk.bx,\"ax\",@progbits\n{body}"),
    );
    let y = gas(
        &t,
        "as",
        &["--32"],
        "y.s",
        &format!("\t.section .text,\"axG\",@progbits,__i686.get_pc_thunk.bx,comdat\n{body}"),
    );
    for (name, inputs) in [("xy.o", [&x, &y]), ("yx.o", [&y, &x])] {
        let out = t.path(name);
        assert_success(&ld(&["-m", "elf_i386", "-r"], &[inputs[0], inputs[1]], &out));
        let symbols = readelf_stdout(&["-sW"], &out);
        let definitions = symbols.lines().filter(|l| l.ends_with(" __i686.get_pc_thunk.bx")).count();
        assert_eq!(definitions, 1, "{name}:\n{symbols}");
        assert!(!symbols.lines().any(|l| l.ends_with(" __i686.get_pc_thunk.bx") && l.contains(" UND ")));
    }
}

/// PR ld/247: references from `.gcc_except_table` to a discarded duplicate
/// `.gnu.linkonce.t` section were reported as errors.
/// Checks the link succeeds silently and the kept copy's table points
/// into the kept function.
#[test]
fn pr_247_gcc_except_table_reference_to_discarded_linkonce_is_accepted() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let linkonce = "\t.section .gnu.linkonce.t.f,\"ax\",@progbits\n\t.globl f\n\t.type f,@function\n\
                    f:\tmovl $7, %eax\n.L1:\tret\n.L2:\n\
                    \t.section .gcc_except_table,\"a\",@progbits\n\t.long .L1-f\n\t.quad .L1\n\t.quad .L2\n";
    let a = gas(&t, "as", &[], "a.s", linkonce);
    let b = gas(&t, "as", &[], "b.s", linkonce);
    let m = gas(
        &t,
        "as",
        &[],
        "m.s",
        "\t.text\n\t.globl _start\n_start:\tcall f\n\tmov %eax, %edi\n\tmov $60, %eax\n\tsyscall\n",
    );
    let exe = t.path("except");
    let stderr = assert_success(&ld(&[], &[&a, &b, &m], &exe));
    assert!(!stderr.contains("discarded"), "{stderr}");
    assert_eq!(run(&exe).status.code(), Some(7));
    let f = b01_symbol(&readelf_stdout(&["-sW"], &exe), "f");
    let (_, offset) = b01_section(&readelf_stdout(&["-SW"], &exe), ".gcc_except_table");
    let bytes = std::fs::read(&exe).unwrap();
    let table = &bytes[offset..offset + 20];
    assert_eq!(u32::from_le_bytes(table[0..4].try_into().unwrap()), 5, "{table:x?}");
    assert_eq!(u64::from_le_bytes(table[4..12].try_into().unwrap()), f + 5, "{table:x?}");
    assert_eq!(u64::from_le_bytes(table[12..20].try_into().unwrap()), f + 6, "{table:x?}");
}

/// The PR ld/247 link in LLD mode, which ld.lld refuses: the second copy's
/// table records belong to the losing copy and no kept FDE reads them, so
/// LLD mode links it as GNU ld does, writing zero there (GCC 14's LoongArch
/// exception tables need this).
#[test]
fn pr_247_lld_mode_links_dead_except_table_records() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    // An inline function's code in a COMDAT group, its exception table
    // outside the group: the second copy's table points into a discarded
    // section, as in GCC 14's LoongArch output.
    let comdat = "\t.section .text.f,\"axG\",@progbits,f,comdat\n\t.weak f\n\t.type f,@function\n\
                  f:\tmovl $7, %eax\n.L1:\tret\n.L2:\n\
                  \t.section .gcc_except_table,\"a\",@progbits\n\t.quad .L1\n\t.quad .L2\n";
    let a = gas(&t, "as", &[], "a.s", comdat);
    let b = gas(&t, "as", &[], "b.s", comdat);
    let m = gas(&t, "as", &[], "m.s", "\t.text\n\t.globl _start\n_start:\tcall f\n\tret\n");
    let lld = bald_as(t.dir.path(), "ld.lld");
    let exe = t.path("except");
    let out = link_with(Command::new(&lld), &[], &[&a, &b, &m], &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let f = b01_symbol(&readelf_stdout(&["-sW"], &exe), "f");
    let (_, offset) = b01_section(&readelf_stdout(&["-SW"], &exe), ".gcc_except_table");
    let bytes = std::fs::read(&exe).unwrap();
    let words: Vec<u64> =
        bytes[offset..offset + 32].chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(words, [f + 5, f + 6, 0, 0], "{words:x?}");
    assert_success(&ld(&[], &[&a, &b, &m], &t.path("gnu")));
}

/// PR ld/251: `ld -r` wrote zero section indices into a group whose
/// members include relocation sections.
/// Checks the relocatable output's group lists the code, data and both
/// reloc sections, with no section 0 and no readelf complaints.
#[test]
fn pr_251_ld_r_keeps_reloc_sections_in_section_group() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "group.s",
        "\t.section .text.foo,\"axG\",@progbits,foo,comdat\n\t.globl foo\nfoo:\tcall bar\n\tret\n\
         \t.section .data.foo,\"awG\",@progbits,foo,comdat\n\t.quad foo\n\
         \t.text\n\t.globl bar\nbar:\tret\n",
    );
    assert!(readelf_stdout(&["-gW"], &object).contains(".rela.text.foo"));
    let partial = t.path("partial.o");
    assert_success(&ld(&["-r"], &[&object], &partial));
    let again = t.path("again.o");
    assert_success(&ld(&["-r"], &[&partial], &again));
    for file in [&partial, &again] {
        let out = Command::new("readelf").args(["-gW"]).arg(file).output().unwrap();
        let groups = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success() && out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
        for member in [".text.foo", ".data.foo", ".rela.text.foo", ".rela.data.foo"] {
            assert!(groups.lines().any(|l| l.trim_end().ends_with(&format!(" {member}"))), "{member}:\n{groups}");
        }
        assert!(!groups.contains("[    0]"), "{groups}");
    }
    let exe = t.path("group");
    assert_success(&ld(&["-e", "foo"], &[&again], &exe));
}

/// PR ld/338: a symbol referenced by an object, then assigned in the
/// script after being used on the right of another assignment, hit an
/// assertion in `bfd_link_add_undef`.
/// Checks the link succeeds and both script symbols get `.data`'s address.
#[test]
fn pr_338_script_assignment_of_previously_undefined_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let foo = cc(
        &t,
        "gcc",
        &["-O0", "-fno-pie"],
        "foo.c",
        "long jiffies_64 = 1;\nextern long jiffies;\nextern int bar (void);\n\
         int _start (void) { return jiffies != 0; }\nint __start (void) { bar (); return _start (); }\n",
    );
    let bar_c = "extern long jiffies;\nint bar (void) { return jiffies != 0; }\n";
    let bar = cc(&t, "gcc", &["-O0", "-fno-pie"], "bar.c", bar_c);
    let script = t.path("undefined.ld");
    std::fs::write(
        &script,
        "jiffies_64 = jiffies;\nSECTIONS {\n .text : { *(.text*); }\n .data : { *(.data*); }\n\
         jiffies = LOADADDR (.data);\n}\n",
    )
    .unwrap();
    let exe = t.path("a.out");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&foo, &bar], &exe));
    let (data, _) = b01_section(&readelf_stdout(&["-SW"], &exe), ".data");
    let symbols = readelf_stdout(&["-sW"], &exe);
    assert_eq!(b01_symbol(&symbols, "jiffies"), data, "{symbols}");
    assert_eq!(b01_symbol(&symbols, "jiffies_64"), data, "{symbols}");
}

/// PR ld/349: `ld -r` silently renamed the second of two same-named input
/// sections with different flags (`.abcxyz` became `.abcxyz.1`).
/// Checks both sections keep their name and each holds its own contents.
#[test]
fn pr_349_ld_r_keeps_same_named_sections_with_different_flags() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let one = gas(&t, "as", &[], "pr349-1.s", " .section \".abcxyz\",\"ax\",%progbits\n .long 1\n");
    let two = gas(&t, "as", &[], "pr349-2.s", " .section \".abcxyz\",\"\",%progbits\n .long 2\n");
    let out = t.path("pr349.o");
    assert_success(&ld(&["-r"], &[&one, &two], &out));
    let sections = readelf_stdout(&["-SW"], &out);
    let named: Vec<_> = sections
        .lines()
        .filter_map(|l| l.split_once(']').map(|(_, rest)| rest.trim()))
        .filter(|rest| rest.starts_with(".abcxyz"))
        .collect();
    assert_eq!(named.len(), 2, "{sections}");
    assert!(named.iter().all(|rest| rest.split_whitespace().next() == Some(".abcxyz")), "{sections}");
    assert!(named.iter().any(|rest| rest.contains(" AX ")), "{sections}");
    let dump = objdump(&["-s", "-j", ".abcxyz"], &out);
    assert!(dump.contains(" 0000 01000000 ") && dump.contains(" 0000 02000000 "), "{dump}");
}
