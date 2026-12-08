//! Batch b32: GNU ld PRs 26655-27230.

use super::*;

/// The `readelf -h` OS/ABI line of `image`.
fn b32_osabi(image: &Path) -> String {
    let header = readelf_stdout(&["-h"], image);
    header.lines().find(|l| l.contains("OS/ABI:")).unwrap_or_else(|| panic!("no OS/ABI:\n{header}")).to_string()
}

/// PR ld/26655: GOT entries for power10 `@got@pcrel` references to symbols
/// that a version script makes local were allocated before the symbols
/// became local, leaving R_PPC64_NONE dynamic relocations behind.
/// Checks the shared object has no R_PPC64_NONE and no dynamic symbol for the
/// localized variable.
#[test]
fn pr_26655_ppc64_power10_got_pcrel_no_none_dynrelocs() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &["-mpower10"],
        "p.s",
        "\t.abiversion 2\n\t.text\n\t.globl get\n\t.type get,@function\nget:\n\t.localentry get,1\n\
         \tpld 3,var@got@pcrel\n\tlwa 3,0(3)\n\tblr\n\t.size get,.-get\n\
         \t.data\n\t.globl var\n\t.type var,@object\nvar:\n\t.long 42\n\t.size var,4\n",
    );
    write(&t, "p.ver", "{ global: get; local: *; };\n");
    let lib = t.path("p.so");
    let ver = format!("--version-script={}", t.path("p.ver").display());
    assert_success(&ld(&["-shared", &ver], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains("R_PPC64_NONE"), "{relocs}");
    let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(!dynsym.lines().any(|l| l.ends_with(" var")), "{dynsym}");
}

/// PR ld/26656: power10 (`@notoc`) calls to `__tls_get_addr` in a shared
/// library lacked the `__tls_get_addr_opt` stub while DT_PPC64_OPT still
/// promised it, so glibc's cached lookup returned garbage (0x1001).
/// Checks a power10 library's general-dynamic thread-locals read correctly
/// under qemu.
#[test]
fn pr_26656_ppc64_power10_tls_get_addr_notoc_stub() {
    if !have(&["powerpc64le-linux-gnu-gcc", "powerpc64le-linux-gnu-objdump", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "powerpc64le-linux-gnu-gcc",
        &["-O2", "-fPIC", "-mcpu=power10"],
        "l.c",
        "__thread int tv = 7;\n__thread int tw = 35;\nint get(void) { return tv + tw; }\n",
    );
    let disassembly = tool_stdout("powerpc64le-linux-gnu-objdump", &["-dr"], &object);
    assert!(disassembly.contains("R_PPC64_REL24_NOTOC\t__tls_get_addr"), "{disassembly}");
    let lib = t.path("libl.so");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc").arg("-shared").arg(&object).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    write(&t, "m.c", "int get(void);\nint main(void) { return get() == 42 && get() == 42 ? 0 : 1; }\n");
    let exe = t.path("m");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc")
        .args(["-mcpu=power10", "m.c"])
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output();
    assert_success(&out.unwrap());
    let result = Command::new("qemu-ppc64le-static")
        .args(["-cpu", "power10", "-L", "/usr/powerpc64le-linux-gnu"])
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(0), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/26659: on x86-64 PE, a call to an undefined weak function failed
/// with "relocation truncated to fit: R_X86_64_PC32" after the image base
/// moved above 4 GiB.
/// Checks the upstream reproducer links and its `.refptr` words are zero.
#[test]
fn pr_26659_pe_x86_64_weak_undefined_call() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "w.s",
        "\t.text\n\t.globl foo\n\t.def foo; .scl 2; .type 32; .endef\nfoo:\n\
         \tpushq %rbp\n\tmovq %rsp, %rbp\n\tsubq $32, %rsp\n\tmovl %ecx, 16(%rbp)\n\
         \tmovq .refptr.bar1(%rip), %rax\n\ttestq %rax, %rax\n\tje .L2\n\tcall bar1\n.L2:\n\
         \tmovq .refptr.bar2(%rip), %rax\n\ttestq %rax, %rax\n\tje .L3\n\tcall bar2\n.L3:\n\
         \tmovl 16(%rbp), %eax\n\timull %eax, %eax\n\taddq $32, %rsp\n\tpopq %rbp\n\tret\n\
         \t.weak bar2\n\t.weak bar1\n\
         \t.def bar1; .scl 2; .type 32; .endef\n\t.def bar2; .scl 2; .type 32; .endef\n\
         \t.section .rdata$.refptr.bar2, \"dr\"\n\t.globl .refptr.bar2\n\t.linkonce discard\n\
         .refptr.bar2:\n\t.quad bar2\n\
         \t.section .rdata$.refptr.bar1, \"dr\"\n\t.globl .refptr.bar1\n\t.linkonce discard\n\
         .refptr.bar1:\n\t.quad bar1\n",
    );
    let exe = t.path("w.exe");
    let stderr = assert_success(&ld(&["-m", "i386pep", "-e0"], &[&object], &exe));
    assert!(!stderr.contains("truncated"), "{stderr}");
    let symbols = nm(&[], &exe);
    for name in [".refptr.bar1", ".refptr.bar2"] {
        let address = symbols
            .lines()
            .find(|l| l.ends_with(&format!(" {name}")))
            .and_then(|l| u64::from_str_radix(l.split_whitespace().next().unwrap(), 16).ok())
            .unwrap_or_else(|| panic!("no {name}:\n{symbols}"));
        let start = format!("--start-address=0x{address:x}");
        let stop = format!("--stop-address=0x{:x}", address + 8);
        let dump = objdump(&["-s", "-j", ".rdata", &start, &stop], &exe);
        let row = dump.lines().find(|l| l.trim_start().starts_with(&format!("{address:x} "))).unwrap();
        assert!(row.contains("00000000 00000000"), "{name}:\n{dump}");
    }
}

/// PR ld/26681: under `--gc-sections` a note section with SHF_LINK_ORDER
/// pointing at a discarded section was kept, and the link failed ("sh_link
/// of section `.gnu.note1' points to discarded section").
/// Checks the link succeeds and the note is collected with its section.
#[test]
fn pr_26681_link_order_note_collected_with_its_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "n.s",
        "\t.text\n\t.globl _start\n_start:\n\t.nop\n\t.section .unused1, \"ax\", %progbits\n\t.nop\n\
         \t.section .gnu.note1, \"o\", %note, .unused1\n\t.word 2\n",
    );
    let exe = t.path("n");
    let out = ld(&["--gc-sections", "--print-gc-sections", "-e", "_start"], &[&object], &exe);
    let stderr = assert_success(&out);
    assert!(stderr.contains("removing unused section '.gnu.note1'"), "{stderr}");
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(!sections.contains(".gnu.note1") && !sections.contains(".unused1"), "{sections}");
}

/// PR ld/26806: an LTO shared library kept a symbol (`getpid`) that only
/// the pre-optimization IR referenced in `.symtab` and `.dynsym`.
/// Checks neither symbol table mentions `getpid`.
#[test]
fn pr_26806_lto_drops_symbol_optimized_away() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "p.c",
        "#include <unistd.h>\nint foo (int x) { if (__builtin_constant_p (x)) return getpid (); return 0; }\n",
    );
    let lib = t.path("p.so");
    let out = driver(&t, "gcc").args(["-shared", "-fpic", "-O2", "-flto", "p.c", "-o"]).arg(&lib).output();
    assert_success(&out.unwrap());
    let symtab = nm(&[], &lib);
    assert!(!symtab.contains("getpid"), "{symtab}");
    let dynsym = nm(&["-D"], &lib);
    assert!(!dynsym.contains("getpid"), "{dynsym}");
}

/// PR ld/26815: a shared library taking the address of its own protected
/// function (R_X86_64_PC32 `lea`) was refused ("relocation R_X86_64_PC32
/// against protected symbol `f' can not be used when making a shared
/// object").
/// Checks the library links and a program calling through `g()` runs.
#[test]
fn pr_26815_protected_function_address_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC", "-fvisibility=protected"],
        "pf.c",
        "int f(void) { return 42; }\nvoid *g(void) { return (void *)&f; }\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains("R_X86_64_PC32") && relocs.contains(" f - 4"), "{relocs}");
    let lib = t.path("libpf.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    write(&t, "m.c", "void *g(void);\nint main(void) { return ((int (*)(void))g())() == 42 ? 0 : 1; }\n");
    let exe = t.path("m");
    let out = driver(&t, "gcc").arg("m.c").arg(&lib).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(result.status.code(), Some(0), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/26822: the STT_FILE symbol GNU ld synthesizes for an input without
/// one carried the input's full path, defeating build-directory
/// independence.
/// Checks an input named by absolute path gives no STT_FILE with a `/`.
#[test]
fn pr_26822_synthesized_file_symbol_has_no_directory() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "nf.s", "\t.text\n\t.globl _start\n_start:\n\tcall loc\n\tret\nloc:\n\tret\n");
    let symbols = readelf_stdout(&["-sW"], &object);
    assert!(!symbols.contains(" FILE "), "{symbols}");
    let absolute = std::fs::canonicalize(&object).unwrap();
    let exe = t.path("nf");
    assert_success(&ld(&[], &[&absolute], &exe));
    let symbols = readelf_stdout(&["-sW"], &exe);
    assert!(symbols.lines().any(|l| l.ends_with(" loc")), "{symbols}");
    for line in symbols.lines().filter(|l| l.contains(" FILE ")) {
        assert!(!line.contains('/'), "{symbols}");
    }
}

/// PR ld/26869: an i386 shared object's GOT reference to `__ehdr_start`
/// hit an assertion (".rel.got" overflow) because the GOT slot was sized
/// for a symbolic relocation but written as R_386_RELATIVE.
/// Checks the single dynamic relocation is R_386_RELATIVE.
#[test]
fn pr_26869_i386_got_ehdr_start_relative() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "e.s", "\t.text\nfoo:\n\tpushl __ehdr_start@GOT(%ebx)\n");
    let lib = t.path("e.so");
    assert_success(&ld(&["-shared", "-melf_i386"], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    let dynamic: Vec<&str> = relocs.lines().filter(|l| l.contains("R_386_")).collect();
    assert_eq!(dynamic.len(), 1, "{relocs}");
    assert!(dynamic[0].contains("R_386_RELATIVE"), "{relocs}");
}

/// PR ld/26918: on s390x, a link whose script discards every input
/// (`/DISCARD/ : { *(*) }`) crashed in finish_dynamic_sections with no
/// `.got`, and a static GOTENT reference to a local variable kept dynamic
/// relocations.
/// Checks both links succeed and the static executable has no relocations.
#[test]
fn pr_26918_s390x_discard_all_and_static_gotent() {
    if !have(&["s390x-linux-gnu-gcc", "s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "s390x-linux-gnu-gcc", &["-O2"], "t.c", "int add (int a, int b) { return a + b; }\n");
    write(&t, "t.lds", "SECTIONS { /DISCARD/ : { *(*) } }\n");
    let script = t.path("t.lds");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &t.path("t")));
    let object = gas(
        &t,
        "s390x-linux-gnu-as",
        &["-m64", "-mzarch", "-march=z900"],
        "g.s",
        "\t.text\n\t.align 8\n\t.globl start\n\t.type start, @function\nstart:\n\
         \tlarl %r1,foo@GOTENT\n\tlg %r1,0(%r1)\n\tlgf %r2,0(%r1)\n\tbr %r14\n\t.size start, .-start\n\
         \t.globl foo\n\t.bss\n\t.align 4\n\t.type foo, @object\n\t.size foo, 4\nfoo:\n\t.zero 4\n",
    );
    let exe = t.path("g");
    assert_success(&ld(&["-m", "elf64_s390", "-e", "start", "-static"], &[&object], &exe));
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(relocs.contains("There are no relocations"), "{relocs}");
}

/// PR ld/26936: debug line info of a COMDAT `__x86.get_pc_thunk.bx` copy
/// discarded in favour of a `.gnu.linkonce.t` one lost its relocation and
/// pointed at address 0.
/// Checks the discarded copy's line entry points at the kept thunk.
#[test]
fn pr_26936_discarded_get_pc_thunk_line_info() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let thunk = "\t.globl __x86.get_pc_thunk.bx\n\t.hidden __x86.get_pc_thunk.bx\n\
                 \t.type __x86.get_pc_thunk.bx, %function\n__x86.get_pc_thunk.bx:\n\t.nop\n";
    let group = "\t.section .text.__x86.get_pc_thunk.bx,\"axG\",%progbits,__x86.get_pc_thunk.bx,comdat\n";
    let comdat = format!("{group}{thunk}");
    let a = gas(
        &t,
        "as",
        &["--gen-debug"],
        "a.s",
        &format!("\t.section .gnu.linkonce.t.__x86.get_pc_thunk.bx,\"ax\",%progbits\n{thunk}"),
    );
    let b = gas(
        &t,
        "as",
        &["--gen-debug"],
        "b.s",
        &format!("\t.text\n\t.type _start,\"function\"\n\t.global _start\n_start:\n\t.nop\n{comdat}"),
    );
    let c = gas(&t, "as", &["--gen-debug"], "c.s", &comdat);
    let exe = t.path("lk");
    let args = ["-z", "noseparate-code", "-Ttext-segment", "0x10000", "-z", "max-page-size=0x1000"];
    assert_success(&ld(&args, &[&a, &b, &c], &exe));
    let symbols = nm(&[], &exe);
    let thunk_address = symbols
        .lines()
        .find(|l| l.ends_with(" __x86.get_pc_thunk.bx"))
        .and_then(|l| u64::from_str_radix(l.split_whitespace().next().unwrap(), 16).ok())
        .unwrap_or_else(|| panic!("no thunk:\n{symbols}"));
    let lines = readelf_stdout(&["-wL", "-W"], &exe);
    let cu = lines.split("CU: ").find(|cu| cu.starts_with(t.path("c.s").to_str().unwrap()));
    let cu = cu.unwrap_or_else(|| panic!("no CU for c.s:\n{lines}"));
    let entry = cu.lines().find(|l| l.starts_with("c.s") && l.contains(" x")).unwrap_or_else(|| panic!("{lines}"));
    let address = entry.split_whitespace().find(|f| f.starts_with("0x")).unwrap();
    assert_eq!(u64::from_str_radix(&address[2..], 16).unwrap(), thunk_address, "{lines}");
}

/// PR ld/26978: a weak `foo@@v1` plus a global `foo@v1` was a multiple
/// definition in one order but not the reverse (and global/weak swapped).
/// Checks all weak/global mixes link in either order with `foo@@v1` taking
/// the global definition, and two globals are a clean error.
#[test]
fn pr_26978_default_and_hidden_version_weak_mix() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let def = |name: &str, bind: &str| {
        gas(&t, "as", &[], name, &format!("\t{bind} foo\n\t.symver foo, foo@@@v1\nfoo:\n\t.octa 0\n"))
    };
    let hid = |name: &str, bind: &str| {
        gas(&t, "as", &[], name, &format!("\t{bind} foo_v1\n\t.symver foo_v1, foo@v1\nfoo_v1:\n\t.octa 0\n"))
    };
    let (def_weak, def_global) = (def("dw.s", ".weak"), def("dg.s", ".globl"));
    let (hid_weak, hid_global) = (hid("hw.s", ".weak"), hid("hg.s", ".globl"));
    write(&t, "v.ver", "v1 {};\n");
    let ver = format!("--version-script={}", t.path("v.ver").display());
    for (first, second, global) in [
        (&def_weak, &hid_global, "foo_v1"),
        (&hid_global, &def_weak, "foo_v1"),
        (&def_global, &hid_weak, "foo@@v1"),
        (&hid_weak, &def_global, "foo@@v1"),
    ] {
        let lib = t.path("v.so");
        assert_success(&ld(&["-shared", &ver], &[first.as_path(), second.as_path()], &lib));
        let dynsym = readelf_stdout(&["--dyn-syms", "-W"], &lib);
        let value = |name: &str| {
            let suffix = format!(" {name}");
            let line = dynsym.lines().find(|l| l.ends_with(&suffix)).unwrap_or_else(|| panic!("{dynsym}"));
            line.split_whitespace().nth(1).unwrap().to_string()
        };
        assert!(!dynsym.lines().any(|l| l.ends_with(" foo@v1")), "{dynsym}");
        assert_eq!(value("foo@@v1"), value(global), "{first:?} {second:?}\n{dynsym}");
    }
    let stderr = rejected(&ld(&["-shared", &ver], &[&def_global, &hid_global], &t.path("e.so")));
    assert!(stderr.contains("foo@@v1"), "{stderr}");
}

/// PR ld/27016: relaxing a non-PIC `mov foo@GOTPCREL(%rip), %r11` against
/// an absolute symbol to `mov $imm, %r11` dropped the REX.B bit and
/// clobbered another register.
/// Checks both GOTPCREL and REX_GOTPCRELX forms load the absolute value at
/// run time.
#[test]
fn pr_27016_gotpcrel_absolute_symbol_rex_register() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "\t.text\n\t.globl _start\n_start:\n\tmovq thesym@GOTPCREL(%rip), %r11\n\tmovl (%r11), %edi\n\
                  \taddl $1, %edi\n\tmovq thesym@GOTPCREL(%rip), %r11\n\tmovl %edi, (%r11)\n\tmovl (%r11), %edi\n\
                  \tmovl $60, %eax\n\tsyscall\n\t.section .mydata,\"aw\",@progbits\n\t.long 41\n";
    let abs = gas(&t, "as", &[], "abs.s", "\t.globl thesym\nthesym = 0x500000\n");
    for relax in ["no", "yes"] {
        let flag = format!("-mrelax-relocations={relax}");
        let object = gas(&t, "as", &[flag.as_str()], &format!("m{relax}.s"), source);
        let exe = t.path(&format!("m{relax}"));
        assert_success(&ld(&["--section-start=.mydata=0x500000"], &[&object, &abs], &exe));
        let result = run(&exe);
        assert_eq!(result.status.code(), Some(42), "relax={relax}\n{}", objdump(&["-dw"], &exe));
    }
}

/// PR ld/27050: `ld -no-pie` (single dash) was rejected as an ambiguous
/// grouped short option.
/// Checks `-pie -no-pie` links an ET_EXEC executable.
#[test]
fn pr_27050_single_dash_no_pie() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "s.s", "\t.text\n\t.globl _start\n_start:\n\tret\n");
    let exe = t.path("s");
    assert_success(&ld(&["-pie", "-no-pie"], &[&object], &exe));
    let header = readelf_stdout(&["-h"], &exe);
    assert!(header.contains("EXEC (Executable file)"), "{header}");
}

/// PR ld/27091: an executable or shared object built from an SHF_GNU_RETAIN
/// section was marked ELFOSABI_GNU, though the flag means nothing there.
/// Checks both outputs keep OS/ABI "UNIX - System V".
#[test]
fn pr_27091_retain_section_no_gnu_osabi_in_final_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "r.s",
        "\t.type _start,\"function\"\n\t.section .text,\"axR\",%progbits\n\t.global _start\n_start:\n\t.nop\n",
    );
    assert!(b32_osabi(&object).contains("GNU"), "{}", b32_osabi(&object));
    let exe = t.path("r");
    assert_success(&ld(&["-e", "_start"], &[&object], &exe));
    assert!(b32_osabi(&exe).contains("UNIX - System V"), "{}", b32_osabi(&exe));
    let lib = t.path("r.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    assert!(b32_osabi(&lib).contains("UNIX - System V"), "{}", b32_osabi(&lib));
}

/// PR ld/27122: `ld -r` of a non-LTO object and a GCC LTO object (no plugin)
/// produced an object whose final LTO link lost the non-LTO code
/// ("undefined reference to `a'").
/// Checks the relocatable output links with `-flto` and runs.
#[test]
fn pr_27122_relocatable_mixed_lto_and_plain_objects() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = cc(&t, "gcc", &["-O2"], "a.c", "#include <stdio.h>\nvoid a(void) { puts(\"a\"); }\n");
    let b = cc(&t, "gcc", &["-O2", "-flto"], "b.c", "void a(void);\nint main(void) { a(); return 0; }\n");
    let merged = t.path("o.o");
    assert_success(&ld(&["-r"], &[&a, &b], &merged));
    let exe = t.path("o2");
    let out = driver(&t, "gcc").args(["-O2", "-flto"]).arg(&merged).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "a\n");
}

/// PR ld/27200: `ld -r -b binary` on RISC-V wrote e_flags 0 (soft-float),
/// so the blob could not be linked with double-float objects.
/// Checks the blob links first or last with lp64d and lp64 code, and the
/// output takes the code's float ABI.
#[test]
fn pr_27200_riscv_binary_blob_float_abi() {
    if !have(&["riscv64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "font.psf", "hello");
    let blob = t.path("font.o");
    let out = gnu()
        .current_dir(t.dir.path())
        .args(["-m", "elf64lriscv", "-r", "-b", "binary", "font.psf", "-o"])
        .arg(&blob)
        .output()
        .unwrap();
    assert_success(&out);
    let source = "extern char _binary_font_psf_start[];\nchar *_start(void) { return _binary_font_psf_start; }\n";
    let double = cc(&t, "riscv64-linux-gnu-gcc", &["-O2"], "kd.c", source);
    let soft = cc(&t, "riscv64-linux-gnu-gcc", &["-O2", "-mabi=lp64", "-march=rv64imac"], "ks.c", source);
    for (code, abi) in [(&double, "double-float ABI"), (&soft, "soft-float ABI")] {
        for blob_first in [false, true] {
            let (blob, code) = (blob.as_path(), code.as_path());
            let inputs: [&Path; 2] = if blob_first { [blob, code] } else { [code, blob] };
            let exe = t.path("k");
            assert_success(&ld(&["-m", "elf64lriscv", "-e", "_start"], &inputs, &exe));
            let header = readelf_stdout(&["-h"], &exe);
            assert!(header.contains(abi), "{inputs:?}\n{header}");
        }
    }
}

/// PR ld/27230: GNU ld's default scripts lacked the DWARF 5 sections
/// (`.debug_line_str`, `.debug_loclists`, `.debug_rnglists`, ...), placing
/// them as orphans.
/// Checks they come out non-allocated at address 0 and the program runs.
#[test]
fn pr_27230_dwarf5_sections_non_allocated() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "d5.c",
        "#include <stdio.h>\n\
         __attribute__((noinline)) static int sq(int x) { int y = x * x; printf(\"%d\\n\", y); return y + 1; }\n\
         __attribute__((cold, noinline)) int rare(int v) { return sq(v) - 3; }\n\
         int main(int argc, char **argv) {\n  int r = sq(argc + 5);\n  if (argc > 3) r = rare(r);\n\
         return r == 37 ? 0 : 1;\n}\n",
    );
    let exe = t.path("d5");
    let out = driver(&t, "gcc").args(["-O2", "-gdwarf-5", "d5.c", "-o"]).arg(&exe).output();
    assert_success(&out.unwrap());
    assert_eq!(run(&exe).status.code(), Some(0));
    let sections = readelf_stdout(&["-SW"], &exe);
    for name in [".debug_line_str", ".debug_loclists", ".debug_rnglists"] {
        let line = sections
            .lines()
            .find(|l| l.contains(&format!(" {name} ")))
            .unwrap_or_else(|| panic!("no {name}:\n{sections}"));
        let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
        assert_eq!(fields[2], "0000000000000000", "{line}");
        assert!(!fields[6].contains('A'), "{line}");
    }
}

/// PR ld/27180: on RISC-V a PCREL_HI20/LO12_I pair against an absolute
/// symbol out of `auipc` range is rewritten to `lui`; with `--emit-relocs`
/// the stale PC-relative relocations crashed ld, and the fix rewrites them
/// to HI20/LO12_I.
/// Checks the code loads the symbol and the emitted relocations match it.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 27180): RISC-V --emit-relocs keeps PCREL_HI20/LO12_I on instructions rewritten to lui/addi (GNU emits HI20/LO12_I)"]
fn pr_27180_riscv_emit_relocs_absolute_pcrel_rewrite() {
    if !have(&["riscv64-linux-gnu-gcc", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-O2", "-fno-pic", "-mcmodel=medany"],
        "rv.c",
        "extern int mysymbol[0];\nint *_start(void) { return mysymbol; }\n",
    );
    write(&t, "rv.ld", "ENTRY(_start)\nSECTIONS\n{\n  mysymbol = 0x1000;\n  .text 0x90000000 : { *(.text) }\n}\n");
    let exe = t.path("rv");
    let script = t.path("rv.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap(), "--emit-relocs"], &[&object], &exe));
    let disassembly = tool_stdout("riscv64-linux-gnu-objdump", &["-d"], &exe);
    assert!(disassembly.contains("90000000:\t00001537"), "{disassembly}");
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(!relocs.contains("R_RISCV_PCREL_HI20") && !relocs.contains("R_RISCV_PCREL_LO12_I"), "{relocs}");
    assert!(relocs.contains("R_RISCV_HI20") && relocs.contains("R_RISCV_LO12_I"), "{relocs}");
}
