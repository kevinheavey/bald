//! Batch b30: GNU ld PRs 25354-26047.

use super::*;

/// `(offset, vaddr, paddr)` of each PT_LOAD in `readelf -lW` order.
fn b30_load_segments(exe: &Path) -> Vec<(u64, u64, u64)> {
    let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    readelf_stdout(&["-lW"], exe)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.first() == Some(&"LOAD")).then(|| (hex(fields[1]), hex(fields[2]), hex(fields[3])))
        })
        .collect()
}

/// The value `nm` reports for `name` in `file`.
fn b30_symbol(file: &Path, name: &str) -> Option<u64> {
    nm(&[], file).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() == 3 && fields[2] == name).then(|| u64::from_str_radix(fields[0], 16).unwrap())
    })
}

/// PR ld/25354: with a script that leaves no room for headers and exactly
/// enough program headers to fill a page (72 on RISC-V), GNU ld put the
/// headers in the first PT_LOAD and moved its VirtAddr/PhysAddr back a page.
/// Checks the first PT_LOAD starts at the first section's VMA and LMA for
/// header counts around a page's worth.
#[test]
fn pr_25354_riscv_page_of_program_headers_keeps_first_load_address() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "r.s", ".text\n.globl _start\n_start: nop\n");
    for count in 66..=76 {
        let mut script = String::from(
            "MEMORY { virt : ORIGIN = 0x100000, LENGTH = 0x200000\n\
             phys : ORIGIN = 0x10000, LENGTH = 0x200000 }\n\
             __phys_ptr = ORIGIN(phys);\nSECTIONS {\n . = ORIGIN(virt);\n",
        );
        for i in 0..count {
            let body = if i == 0 { "*(.text) " } else { "" };
            script.push_str(&format!(
                " .s{i} . : AT(__phys_ptr) {{ {body}. += 0x100; }}\n __phys_ptr += SIZEOF(.s{i});\n . += 0x100;\n"
            ));
        }
        script.push_str("}\n");
        let script_path = t.path(&format!("t{count}.ld"));
        std::fs::write(&script_path, script).unwrap();
        let exe = t.path(&format!("r{count}"));
        let script_arg = script_path.to_str().unwrap();
        assert_success(&ld(&["-m", "elf64lriscv", "-T", script_arg], &[&object], &exe));
        let loads = b30_load_segments(&exe);
        let (_, vaddr, paddr) = loads[0];
        assert_eq!((vaddr, paddr), (0x10_0000, 0x1_0000), "{count} sections:\n{}", readelf_stdout(&["-lW"], &exe));
    }
}

/// PR ld/25384: on PowerPC64 ELFv1 a read-only initialised pointer to a
/// library function made ld create a .dynbss copy (R_PPC64_COPY) of its
/// function descriptor; with BIND_NOW libraries, a library's PLT slot was
/// filled from the not-yet-copied descriptor and the program crashed.
/// Checks no copy relocation is made and the program runs.
#[test]
fn pr_25384_ppc64_elfv1_function_pointer_in_rodata_needs_no_copy() {
    if !have(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "like-pthread.c", "void implementation (void) {}\n");
    write(
        &t,
        "like-dl.c",
        "extern void implementation (void) __attribute__ ((weak));\n\
         void use_implementation (void) { if (implementation != 0) implementation (); }\n",
    );
    write(
        &t,
        "shared.c",
        "extern void use_implementation (void);\nextern void _exit (int);\n\
         void call_dlopen (void) { use_implementation (); _exit (0); }\n",
    );
    write(
        &t,
        "main.s",
        "\t.section .rodata\nptr:\n\t.quad alias\n\t.weakref alias, implementation\n\
         \t.section \".opd\",\"aw\"\n\t.align 3\n\t.globl main\nmain:\n\t.quad .L.main,.TOC.@tocbase\n\
         \t.text\n\t.type main, @function\n.L.main:\n\tbl call_dlopen\n\tnop\n",
    );
    let gcc = "powerpc64-linux-gnu-gcc";
    for (lib, src) in [("liblike-pthread.so", "like-pthread.c"), ("liblike-dl.so", "like-dl.c")] {
        assert_success(&driver(&t, gcc).args(["-fPIC", "-shared", "-Wl,-z,now", "-o", lib, src]).output().unwrap());
    }
    let out = driver(&t, gcc)
        .args(["-fPIC", "-shared", "-o", "libshared.so", "shared.c", "-Wl,--no-as-needed", "-L."])
        .args(["-llike-dl", "-llike-pthread"])
        .output()
        .unwrap();
    assert_success(&out);
    let exe = t.path("main");
    let rpath = format!("-Wl,-rpath,{}", t.dir.path().display());
    let out = driver(&t, gcc).args(["-o", "main", "main.s", &rpath, "-Wl,--no-as-needed", "-L.", "-lshared"]).output();
    assert_success(&out.unwrap());
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(!relocs.contains("R_PPC64_COPY"), "{relocs}");
    for bind_now in ["", "1"] {
        let mut command = Command::new("qemu-ppc64-static");
        command.args(["-L", "/usr/powerpc64-linux-gnu"]).arg(&exe).env("LD_LIBRARY_PATH", t.dir.path());
        if !bind_now.is_empty() {
            command.env("LD_BIND_NOW", bind_now);
        }
        let result = command.output().unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(0), "LD_BIND_NOW={bind_now}: {stderr}");
    }
}

/// PR ld/25501: RISC-V IFUNC support was missing, so a PIE storing an IFUNC's
/// address in data (glibc's configure probe) hit BFD assertions. Checks the
/// PIE uses R_RISCV_IRELATIVE and both the call and the pointer reach the
/// resolved function under qemu.
#[test]
fn pr_25501_riscv_pie_ifunc_address_in_data() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "i.c",
        "#include <stdio.h>\nstatic int impl(void) { return 42; }\n\
         static int (*resolve(void))(void) { return impl; }\n\
         int foo(void) __attribute__((ifunc(\"resolve\")));\nint (*ptr)(void) = foo;\n\
         int main(void) { printf(\"%d %d\\n\", foo(), ptr()); return 0; }\n",
    );
    let exe = t.path("i");
    let out = driver(&t, "riscv64-linux-gnu-gcc").args(["-fPIE", "-pie", "i.c", "-o", "i"]).output().unwrap();
    assert_success(&out);
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(relocs.contains("R_RISCV_IRELATIVE"), "{relocs}");
    let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42 42\n", "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/25527: a bare-metal RISC-V static PIE (custom script, no dynamic
/// linker) was reported to carry no relocations for its function-pointer
/// table, so a self-relocating loader could not rebase it. Checks each table
/// word gets an R_RISCV_RELATIVE whose addend is the function's address.
#[test]
fn pr_25527_riscv_static_pie_keeps_relative_relocations() {
    if !have(&["riscv64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-O1", "-fPIE"],
        "simple.c",
        "typedef void (*fptr)(void);\nvoid func1(void) {}\nvoid func2(void) {}\n\
         const fptr table[] = { func1, func2, };\nint _start(int i) { table[i](); return 0; }\n",
    );
    let script = t.path("linker.ld");
    std::fs::write(&script, "ENTRY(_start)\nSECTIONS { . = 0x00001000; }\n").unwrap();
    let exe = t.path("simple");
    let script = script.to_str().unwrap();
    assert_success(&ld(&["-static", "-pie", "--no-dynamic-linker", "-T", script], &[&object], &exe));
    let relocs = readelf_stdout(&["-rW"], &exe);
    let mut addends: Vec<u64> = relocs
        .lines()
        .filter(|line| line.contains("R_RISCV_RELATIVE"))
        .map(|line| u64::from_str_radix(line.split_whitespace().last().unwrap(), 16).unwrap())
        .collect();
    addends.sort_unstable();
    let mut expected = vec![b30_symbol(&exe, "func1").unwrap(), b30_symbol(&exe, "func2").unwrap()];
    expected.sort_unstable();
    assert_eq!(addends, expected, "{relocs}");
}

/// PR ld/25540: naming the same file for `-Map` and `-o` made ld silently
/// write a corrupt output. Checks the link is either refused cleanly or
/// leaves a valid ELF executable.
#[test]
fn pr_25540_map_file_same_as_output() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "m.s", ".globl _start\n_start: ret\n");
    let exe = t.path("same.out");
    let map = format!("-Map={}", exe.display());
    let out = ld(&[map.as_str()], &[&object], &exe);
    if out.status.success() {
        let header = readelf_ok(&["-hW"], &exe);
        assert!(header.contains("EXEC"), "{header}");
        let sections = readelf_ok(&["-SW"], &exe);
        assert!(sections.contains(".text"), "{sections}");
    } else {
        rejected(&out);
    }
}

/// PR ld/25593: with LTO and --as-needed, ld added DT_NEEDED for libc
/// before the user's library (the plugin's late references were recorded
/// first), so RTLD_NEXT could not reach libc's symbols. Checks the user's
/// library is needed before libc and the program runs.
#[test]
fn pr_25593_lto_as_needed_keeps_needed_order() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "libt.c", "void foo() {}\n");
    let out = driver(&t, "gcc")
        .args(["-o", "libt.so", "-shared", "libt.c", "-Wl,-soname,libt.so", "-fPIC", "-flto"])
        .output();
    assert_success(&out.unwrap());
    let object = cc(&t, "gcc", &["-flto"], "t.c", "void foo(); int main() { foo(); return 0; }\n");
    let exe = t.path("a.out");
    let out = driver(&t, "gcc").arg("-Wl,--as-needed").arg(&object).args(["libt.so", "-o", "a.out"]).output();
    assert_success(&out.unwrap());
    let dynamic = readelf_stdout(&["-dW"], &exe);
    let needed: Vec<&str> = dynamic.lines().filter(|line| line.contains("(NEEDED)")).collect();
    let position = |name: &str| needed.iter().position(|line| line.contains(&format!("[{name}]")));
    let (Some(lib), Some(libc)) = (position("libt.so"), position("libc.so.6")) else {
        panic!("missing NEEDED entries:\n{dynamic}");
    };
    assert!(lib < libc, "libt.so must precede libc.so.6:\n{dynamic}");
    assert_eq!(run_with_library_path(&exe, t.dir.path()).status.code(), Some(0));
}

/// PR ld/25618: with LTO, `--exclude-libs,ALL` no longer hid the symbols of
/// archive members (the IR dummy objects lost the no-export flag). Checks
/// the archive's function is not exported while the object's is.
#[test]
fn pr_25618_lto_exclude_libs_hides_archive_symbols() {
    if !elf_x86_64_host() || !have(&["g++", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-fPIC", "-fvisibility=hidden", "-fvisibility-inlines-hidden", "-flto"];
    let foo = cc(
        &t,
        "g++",
        &flags,
        "foo.cc",
        "__attribute__((visibility(\"default\"))) int foo();\nint foo() { return 100; }\n",
    );
    let bar = cc(
        &t,
        "g++",
        &flags,
        "bar.cc",
        "__attribute__((visibility(\"default\"))) int foo();\n\
         __attribute__((visibility(\"default\"))) int bar();\nint bar() { return foo(); }\n",
    );
    let archive = t.path("foo.a");
    checked(Command::new("ar").arg("rcs").arg(&archive).arg(&foo));
    let lib = t.path("libbar.so");
    let out = driver(&t, "g++")
        .args(["-Wl,--exclude-libs,ALL", "-flto", "-shared", "-o", "libbar.so"])
        .arg(&bar)
        .arg(&archive)
        .output();
    assert_success(&out.unwrap());
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsym_defines(&dynsyms, "_Z3barv"), "{dynsyms}");
    assert!(!dynsym_defines(&dynsyms, "_Z3foov"), "{dynsyms}");
}

/// PR ld/25681: on AArch64, `-q` (--emit-relocs) with `--defsym=_start=1`
/// and no other data hit a BFD assertion while placing PT_GNU_RELRO.
/// Checks the link succeeds with the entry at 1 and readable headers.
#[test]
fn pr_25681_aarch64_emit_relocs_with_defsym_entry() {
    if !have(&["aarch64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.c", "int main() { return 1; }\n");
    let exe = t.path("a");
    let out = driver(&t, "aarch64-linux-gnu-gcc")
        .args(["-Wl,--defsym=_start=1", "-ffreestanding", "-nostdlib", "-Wl,-q", "a.c", "-o", "a"])
        .output()
        .unwrap();
    let stderr = assert_success(&out);
    assert!(!stderr.contains("assert"), "{stderr}");
    let header = readelf_ok(&["-hW"], &exe);
    let entry = header.lines().find(|line| line.contains("Entry point address")).unwrap();
    assert_eq!(entry.split_whitespace().last(), Some("0x1"), "{header}");
    readelf_ok(&["-lW"], &exe);
}

/// PR ld/25694: on RISC-V, local-exec TLS (`%tprel_hi`) in a PIE reserved
/// dynamic relocations against text, so `-z text` failed with "read-only
/// segment has dynamic relocations". Checks the PIE links under `-z text`,
/// has no DT_TEXTREL and runs.
#[test]
fn pr_25694_riscv_tprel_in_pie_needs_no_text_relocations() {
    if !have(&["riscv64-linux-gnu-g++", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "a.cc",
        "static int a () { return 1; }\nstatic thread_local int (*tlf) () = &a;\n\
         int main(void) { return tlf(); }\n",
    );
    let exe = t.path("a");
    let out = driver(&t, "riscv64-linux-gnu-g++").args(["a.cc", "-o", "a", "-Wl,-z,text", "-pie", "-fPIE"]).output();
    assert_success(&out.unwrap());
    let dynamic = readelf_stdout(&["-dW"], &exe);
    assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
    let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(1), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/25806: a relative name in an implicit linker script's `INPUT` was
/// searched only in the current directory and -L paths, not next to the
/// script (`p/libm.a` containing `INPUT(libm.a.1)`). Checks the archive
/// beside the script is found with no -L.
#[test]
fn pr_25806_script_input_found_next_to_the_script() {
    if !elf_x86_64_host() || !have(&["ar"]) {
        return;
    }
    let t = TestDir::new();
    std::fs::create_dir(t.path("p")).unwrap();
    let member = gas(&t, "as", &["--64"], "p/l.s", ".globl fn\nfn: ret\n");
    checked(Command::new("ar").arg("rcs").arg(t.path("p/libm.a.1")).arg(&member));
    std::fs::write(t.path("p/libm.a"), "INPUT(libm.a.1)\n").unwrap();
    let object = gas(&t, "as", &["--64"], "c.s", ".globl _start\n_start: call fn\n");
    let exe = t.path("c");
    assert_success(&ld(&[], &[&object, &t.path("p/libm.a")], &exe));
    assert!(b30_symbol(&exe, "fn").is_some_and(|value| value != 0), "{}", nm(&[], &exe));
}

/// PR ld/25849: dynamic sections whose contents went away after sizing
/// (PLT/GOT entries removed by relaxation) were left in the output with
/// size zero. Checks a link whose PLT, GOT and TLS references all relax
/// leaves no zero-sized relocation, PLT or GOT section.
#[test]
fn pr_25849_relaxed_away_dynamic_sections_are_not_left_empty() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let helper = gas(&t, "as", &["--64"], "tg.s", ".globl __tls_get_addr\n__tls_get_addr: ret\n");
    let lib = t.path("libtg.so");
    assert_success(&ld(&["-shared"], &[&helper], &lib));
    let object = gas(
        &t,
        "as",
        &["--64"],
        "zz.s",
        "\t.text\n\t.globl _start\n_start:\n\tcall foo@PLT\n\tmovq foo@GOTPCREL(%rip), %rax\n\
         \tdata16 leaq tv@tlsgd(%rip), %rdi\n\t.value 0x6666\n\trex64 call __tls_get_addr@PLT\n\
         \tmovq tv@gottpoff(%rip), %rax\n\tret\n\t.globl foo\nfoo: ret\n\
         \t.section .tbss,\"awT\",@nobits\n\t.globl tv\ntv: .zero 4\n",
    );
    for mode in ["-no-pie", "-pie"] {
        let exe = t.path(&format!("zz{mode}"));
        assert_success(&ld(&[mode], &[&object, &lib], &exe));
        let sections = readelf_stdout(&["-SW"], &exe);
        for line in sections.lines() {
            let Some((_, rest)) = line.split_once(']') else {
                continue;
            };
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if fields.len() < 5 {
                continue;
            }
            let dynamic = [".rel", ".plt", ".got", ".iplt", ".igot"].iter().any(|p| fields[0].starts_with(p));
            if dynamic {
                assert_ne!(u64::from_str_radix(fields[4], 16).ok(), Some(0), "{mode}: {line}\n{sections}");
            }
        }
    }
}

/// PR ld/26002: an unversioned undefined symbol in a library that also
/// needs versioned symbols got version index 0 (VER_NDX_LOCAL) instead of
/// 1 (VER_NDX_GLOBAL). Checks `g` shows as "Base" in `objdump -T`.
#[test]
fn pr_26002_unversioned_undefined_symbol_is_global_version() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "a.ver", "v1 { f; };\n");
    let def = gas(&t, "as", &["--64"], "a.s", ".globl f_v1\n.symver f_v1,f@v1\nf_v1:\ng:\n");
    let lib = t.path("a.so");
    let script = t.path("a.ver");
    assert_success(&ld(&["-shared", "--version-script", script.to_str().unwrap()], &[&def], &lib));
    let user = gas(&t, "as", &["--64"], "a1.s", ".symver f,f@v1\ncall f\ncall g\n");
    let out = t.path("a1.so");
    assert_success(&ld(&["-shared"], &[&user, &lib], &out));
    let dynsyms = objdump(&["-T"], &out);
    let g = dynsyms.lines().find(|line| line.split_whitespace().last() == Some("g")).expect("g in .dynsym");
    assert!(g.contains("Base"), "{dynsyms}");
    let f = dynsyms.lines().find(|line| line.split_whitespace().last() == Some("f")).expect("f in .dynsym");
    assert!(f.contains("(v1)") || f.contains(" v1 "), "{dynsyms}");
}

/// PR ld/26020: an ARM PIE using initial-exec TLS for a variable defined in
/// the executable resolved the TP offset statically but still emitted a
/// dynamic relocation slot, left as R_ARM_NONE at offset 0. Checks there
/// is no R_ARM_NONE and the program reads the variable under qemu.
#[test]
fn pr_26020_arm_pie_initial_exec_tls_has_no_none_relocation() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "arm-linux-gnueabihf-gcc";
    let lib = cc(&t, gcc, &["-O1", "-fPIE"], "tl.c", "__thread int tls = 42;\n");
    let main = cc(
        &t,
        gcc,
        &["-O1", "-fPIE", "-ftls-model=initial-exec"],
        "tm.c",
        "extern __thread int tls;\nint main() { return tls; }\n",
    );
    let exe = t.path("tr");
    let out = driver(&t, gcc).arg("-pie").arg(&lib).arg(&main).arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let relocs = readelf_stdout(&["-rW"], &exe);
    assert!(!relocs.contains("R_ARM_NONE"), "{relocs}");
    let result = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert_eq!(result.status.code(), Some(42), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/26047: GNU ld linked an ET_EXEC input as if it were relocatable;
/// it now refuses it, while `--just-symbols` (PR 26288) still accepts an
/// executable. Checks both.
#[test]
fn pr_26047_executable_input_refused_except_for_just_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let first = gas(&t, "as", &["--64"], "ex.s", ".globl _start, sym\n_start: ret\nsym: ret\n");
    let exe = t.path("exa");
    assert_success(&ld(&[], &[&first], &exe));
    rejected(&ld(&[], &[&exe], &t.path("eb")));
    let user = gas(&t, "as", &["--64"], "ey.s", ".globl _start\n_start: call sym\n");
    let just = format!("--just-symbols={}", exe.display());
    let second = t.path("ey");
    assert_success(&ld(&["-Ttext=0x500000", just.as_str()], &[&user], &second));
    assert_eq!(b30_symbol(&second, "sym"), b30_symbol(&exe, "sym"));
    assert!(b30_symbol(&exe, "sym").is_some());
}

/// PR ld/25490: a `__patchable_function_entries` section without a
/// linked-to section (no SHF_LINK_ORDER, as GCC 9 emitted it) was silently
/// garbage-collected under --gc-sections; GNU ld now refuses it ("need
/// linked-to section for --gc-sections"). Checks the entries are either
/// kept or the link is refused, not silently dropped.
#[test]
#[ignore = "Deliberate choice (GNU ld PR 25490): __patchable_function_entries without SHF_LINK_ORDER silently GC'd (GNU refuses \"need linked-to section\")"]
fn pr_25490_unlinked_patchable_function_entries_not_silently_dropped() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "pfe.s",
        "\t.text\n\t.globl _start\n\t.type _start, %function\n_start:\n\
         \t.section __patchable_function_entries,\"aw\",%progbits\n\t.dc.a .LPFE1\n\
         \t.text\n.LPFE1:\n\t.byte 0\n",
    );
    let exe = t.path("pfe");
    let out = ld(&["--gc-sections", "-e", "_start"], &[&object], &exe);
    if out.status.success() {
        let sections = readelf_stdout(&["-SW"], &exe);
        assert!(sections.contains("__patchable_function_entries"), "entries silently dropped:\n{sections}");
    } else {
        let stderr = rejected(&out);
        assert!(stderr.contains("__patchable_function_entries"), "{stderr}");
    }
}

/// PR ld/25882: `.gnu.attributes` of shared libraries were not checked, so
/// a hard-float PowerPC executable linked against a soft-float library
/// without a word. Checks the floating-point ABI mismatch with the library
/// is diagnosed.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 25882): ppc32: shared library's Tag_GNU_Power_ABI_FP ignored; hard-float exe links against soft-float .so silently"]
fn pr_25882_ppc32_float_abi_of_shared_library_is_checked() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let soft = gas(&t, "powerpc-linux-gnu-as", &[], "ps.s", ".gnu_attribute 4,2\n.globl f\nf: blr\n");
    let hard = gas(&t, "powerpc-linux-gnu-as", &[], "ph.s", ".gnu_attribute 4,1\n.globl _start\n_start: bl f\n");
    let lib = t.path("libps.so");
    assert_success(&ld(&["-shared"], &[&soft], &lib));
    let exe = t.path("ph");
    let stderr = no_crash(&ld(&[], &[&hard, &lib], &exe));
    assert!(stderr.to_lowercase().contains("float"), "float ABI mismatch not diagnosed: {stderr:?}");
}

/// PR ld/25784: an i386 script setting `. = 0x0fffffff80000000` was
/// silently truncated to a 32-bit address. Checks the link is refused.
#[test]
fn pr_25784_i386_address_beyond_32_bits_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "high.s", ".text\n.globl _start\n_start: ret\n");
    let script = t.path("high.t");
    std::fs::write(&script, "SECTIONS {\n  . = 0x0fffffff80000000;\n  .text : { *(.text) }\n}\n").unwrap();
    let out = ld(&["-m", "elf_i386", "-T", script.to_str().unwrap()], &[&object], &t.path("high"));
    let stderr = rejected(&out);
    assert!(stderr.contains(".text") && stderr.contains("ELF32"), "{stderr}");
    // A sign-extended 32-bit address still wraps, as in GNU ld.
    std::fs::write(&script, "SECTIONS {\n  . = 0xffffffff80000000;\n  .text : { *(.text) }\n}\n").unwrap();
    let low = t.path("low");
    assert_success(&ld(&["-m", "elf_i386", "-T", script.to_str().unwrap()], &[&object], &low));
    assert_eq!(b30_symbol(&low, "_start"), Some(0x8000_0000));
}
