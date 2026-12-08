//! Link modes: incremental links, `-q`/--emit-relocs and LTO.

use super::*;

/// Gold PR 14769: with `-z relro`, gold's incremental links produced
/// executables that segfaulted, with `.init_array`/`.fini_array` outside
/// every segment. Incremental `-z relro` links, before and after a change,
/// must run correctly and keep the RELRO sections mapped.
#[test]
fn pr_14769_incremental_relro_executables_run() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "a.c",
        "#include <stdio.h>\nint b(void);\nstatic int inited;\n\
         __attribute__((constructor)) static void init(void) { inited = 1; }\n\
         int main(void) { printf(\"%d %d\\n\", inited, b()); return 0; }\n",
        &[],
    );
    for (value, expected) in [(1, "1 1\n"), (22, "1 22\n")] {
        f.cc("gcc", "b.c", &format!("int b(void) {{ return {value}; }}\n"), &[]);
        f.driver_link_ok("gcc", &["-Wl,--incremental", "-Wl,-z,relro", "a.o", "b.o", "-o", "p"]);
        let run = f.exec("p");
        assert!(run.status.success(), "{:?}", run.status);
        assert_eq!(stdout(&run), expected);
        let segments = f.segments("p");
        let relro = segments.iter().find(|segment| segment.0 == "GNU_RELRO").expect("no PT_GNU_RELRO");
        for name in [".init_array", ".fini_array", ".dynamic"] {
            let (addr, _, size) = f.section("p", name).unwrap_or_else(|| panic!("no {name}"));
            assert!(addr >= relro.2 && addr + size <= relro.2 + relro.4, "{name} outside PT_GNU_RELRO");
            assert!(
                segments
                    .iter()
                    .any(|segment| segment.0 == "LOAD" && addr >= segment.2 && addr + size <= segment.2 + segment.4),
                "{name} outside every PT_LOAD"
            );
        }
    }
}

/// Gold PR 15758 (and its duplicate 15769): `-q` on an object with a TLS
/// access and `.eh_frame` crashed in emit_relocs_scan because the deferred
/// `.eh_frame` layout left its relocation section unset. The link must keep
/// `.rela.text` (with the TLS relocation) and `.rela.eh_frame`.
#[test]
fn pr_15758_emit_relocs_with_tls_and_eh_frame() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "t.c", "__thread int a;\nvoid _start(void) { a = 2; }\n", &["-fPIC", "-O1"]);
    let out = f.gold(&["t.o", "-q", "-o", "t"]);
    let text = no_crash(&out, "-q with TLS");
    assert!(out.status.success(), "{text}");
    let relocs = f.readelf(&["-r"], "t");
    assert!(relocs.contains("'.rela.text'") && relocs.contains("'.rela.eh_frame'"), "{relocs}");
    assert!(relocs.lines().any(|line| line.contains("R_X86_64_TLSGD") && line.contains(" a ")), "{relocs}");
}

/// Gold PR 15864: `--incremental` links without a PLT (static, `-N`,
/// custom entry, `--wrap`) segfaulted in first_plt_entry_offset while
/// writing the incremental GOT/PLT info. Such links, repeated, must produce
/// working programs on x86-64 and i386.
#[test]
fn pr_15864_incremental_link_without_plt() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "t64",
        "\t.text\n\t.globl _sysInit\n_sysInit:\n\tcall __wrap__printf\n\tmov %eax, %edi\n\tmov $60, %eax\n\tsyscall\n\
         \t.globl __wrap__printf\n__wrap__printf:\n\tmov $5, %eax\n\tret\n",
    );
    f.gas(
        "as",
        "t32",
        "\t.text\n\t.globl _sysInit\n_sysInit:\n\tcall __wrap__printf\n\tmov %eax, %ebx\n\tmov $1, %eax\n\tint $0x80\n\
         \t.globl __wrap__printf\n__wrap__printf:\n\tmov $5, %eax\n\tret\n",
        &["--32"],
    );
    let common = ["--incremental", "--wrap", "_printf", "-X", "-N", "-e", "_sysInit"];
    for (emulation, object, exe) in [(None, "t64.o", "h64"), (Some("elf_i386"), "t32.o", "h32")] {
        for _ in 0..2 {
            let mut args: Vec<&str> = emulation.map(|m| vec!["-m", m]).unwrap_or_default();
            args.extend(common);
            args.extend([object, "-o", exe]);
            let out = f.gold(&args);
            let text = no_crash(&out, "incremental link without PLT");
            assert!(out.status.success(), "{args:?}: {text}");
            assert_eq!(f.exec(exe).status.code(), Some(5), "{exe}");
        }
    }
    let out = f.gold(&["--incremental", "t64.o", "-e", "_sysInit", "-o", "plain"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(f.exec("plain").status.code(), Some(5));
}

/// Gold PR 15864's exact command line also places `.text` with
/// `-Ttext 0x0012a000`, which gold and GNU ld accept for a static link.
#[test]
#[ignore = "Bald has this bug (gold PR 15864): Bald fails gold PR 15864's link: in its gold personality it rejects -Ttext 0x12a000 as below its 0x200000 image base"]
fn pr_15864_incremental_link_with_low_ttext() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "t",
        "\t.text\n\t.globl _sysInit\n_sysInit:\n\tcall __wrap__printf\n\tmov %eax, %edi\n\tmov $60, %eax\n\tsyscall\n\
         \t.globl __wrap__printf\n__wrap__printf:\n\tmov $5, %eax\n\tret\n",
    );
    let args =
        ["--incremental", "--wrap", "_printf", "-X", "-N", "-e", "_sysInit", "-Ttext", "0x0012a000", "t.o", "-o", "t"];
    let out = f.gold(&args);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(f.section("t", ".text").map(|section| section.0), Some(0x12a000));
    assert_eq!(f.exec("t").status.code(), Some(5));
}

/// Gold PR 15639: any `-flto` link on arm-linux-gnueabi* failed with
/// "internal error in do_read_symbols" (ARM's symbol reader ran twice). An
/// ARM LTO link must work and the program run.
#[test]
fn pr_15639_arm_lto_link() {
    let Some(f) = Fixture::new(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) else { return };
    let sysroot = "/usr/arm-linux-gnueabihf";
    if !std::path::Path::new(sysroot).join("lib").exists() {
        eprintln!("skipping: no {sysroot} sysroot");
        return;
    }
    f.write("m.c", "#include <stdio.h>\nint f(int);\nint main() { printf(\"%d\\n\", f(41)); return 0; }\n");
    f.write("f.c", "int f(int x) { return x + 1; }\n");
    f.driver_link_ok("arm-linux-gnueabihf-gcc", &["-flto", "-O2", "m.c", "f.c", "-o", "m"]);
    let run = f.qemu("qemu-arm-static", sysroot, "m");
    assert!(run.status.success(), "{:?}\n{}", run.status, stderr(&run));
    assert_eq!(stdout(&run), "42\n");
}
