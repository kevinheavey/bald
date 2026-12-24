#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::{bald_bfd_executable, elf_core::TestDir, elf_tools};
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::process::Command;

#[test]
fn gnu_backend_orphans_follow_target_and_output_kind() {
    let t = TestDir::new();
    let source = t.write("empty.s", ".text\n.globl _start\n_start: nop\n");
    let script = t.write("script.ld",
        "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } /DISCARD/ : { *(.note*) *(.comment) } }",
    );
    for (triple, reference) in [
        ("x86_64-linux-gnu", "ld"),
        ("aarch64-linux-gnu", "aarch64-linux-gnu-ld"),
        ("riscv64-linux-gnu", "riscv64-linux-gnu-ld"),
    ] {
        if Command::new(reference).arg("--version").output().is_err() {
            continue;
        }
        let object = t.path("empty.o");
        Command::new("clang").args(["-target", triple, "-c"]).input_output(&source, &object).checked_output();
        for mode in ["", "-pie", "-shared"] {
            let mut reports = Vec::new();
            for linker in [std::path::PathBuf::from(reference), bald_bfd_executable()] {
                let mut command = Command::new(linker);
                command
                    .env("BALD_CACHE", "0")
                    .args(["--orphan-handling=warn", "--no-dynamic-linker", "-T"])
                    .arg(&script)
                    .input_output(&object, t.path("out"));
                if !mode.is_empty() {
                    command.arg(mode);
                }
                let out = command.checked_output();
                let stderr = String::from_utf8_lossy(&out.stderr);
                let mut names: Vec<_> = stderr
                    .lines()
                    .filter(|line| line.contains("orphan section"))
                    .filter_map(|line| line.split('`').nth(1)?.split('\'').next())
                    .filter(|name| name.contains("got") || name.contains("iplt"))
                    .map(str::to_owned)
                    .collect();
                names.sort();
                names.dedup();
                reports.push(names);
            }
            assert_eq!(reports[0], reports[1], "{triple} {mode}");
        }
    }
}

/// `--unique` keeps orphans apart, and `--orphan-handling=discard` drops them. Neither may touch what the machine's own
/// default script places: an ARM program lost its unwind tables, and a PowerPC one its TOC.
#[test]
fn sections_of_the_machine_are_no_orphans() {
    const SMALL: [&str; 9] = [
        ".sdata",
        ".sdata.x",
        ".sdata2",
        ".sdata2.x",
        ".sbss",
        ".sbss2.x",
        ".scommon",
        ".gnu.linkonce.s.x",
        ".gnu.linkonce.sb2.x",
    ];
    const ARM: [&str; 4] = [".ARM.extab", ".ARM.extab.text.f", ".gnu.linkonce.armextab.f", ".glue_7t"];
    const PPC64: [&str; 5] = [".toc", ".toc1", ".opd", ".branch_lt", ".glink"];
    let t = TestDir::new();
    for (triple, emulation, own) in [
        ("arm-linux-gnueabihf", "armelf_linux_eabi", &[&ARM[..]][..]),
        ("powerpc64-linux-gnu", "elf64ppc", &[&PPC64[..], &SMALL[..]]),
        ("powerpc64le-linux-gnu", "elf64lppc", &[&PPC64[..], &SMALL[..]]),
        ("powerpc-linux-gnu", "elf32ppclinux", &[&[".got1", ".got2", ".branch_lt"][..], &SMALL[..]]),
        ("riscv64-linux-gnu", "elf64lriscv", &[&SMALL[..]]),
        ("s390x-linux-gnu", "elf64_s390", &[]),
    ] {
        let names: Vec<&str> = own.iter().copied().flatten().copied().chain([".mine"]).collect();
        let mut source = ".text\n.globl _start\n_start: .long 0\n".to_owned();
        for name in &names {
            source.push_str(&format!(".section {name},\"aw\"\n.long 0,0\n"));
        }
        let object = t.path("own.o");
        let assembly = t.write("own.s", &source);
        let assembled = Command::new("clang").args(["-target", triple, "-c"]).input_output(&assembly, &object).output();
        if !assembled.is_ok_and(|out| out.status.success()) {
            continue;
        }
        let orphans = |linker: &std::path::Path| {
            let mut command = uncached(linker);
            command.args(["-m", emulation, "--orphan-handling=warn"]).input_output(&object, t.path("out"));
            let stderr = String::from_utf8_lossy(&command.checked_output().stderr).into_owned();
            let named = |line: &str| Some(line.split_once("orphan section `")?.1.split('\'').next()?.to_owned());
            let mut found: Vec<String> = stderr.lines().filter_map(named).collect();
            found.retain(|name| names.contains(&name.as_str()));
            found
        };
        assert_eq!(orphans(&bald_bfd_executable()), [".mine"], "{triple}");
        let reference = format!("{triple}-ld");
        if Command::new(&reference).arg("--version").output().is_ok() {
            assert_eq!(orphans(std::path::Path::new(&reference)), [".mine"], "{reference}");
        }
    }
}

#[test]
fn kernel_pie_script_places_backend_tables_without_iplt_patterns() {
    let t = TestDir::new();
    let source = t.write("start.s", ".text\n.globl _start\n_start: ret\n");
    let object = t.path("start.o");
    assert!(Command::new("as").arg(&source).arg("-o").arg(&object).status().unwrap().success());
    let script = t.write("kernel.ld",
        "SECTIONS { .text : { *(.text) } .got.plt : { *(.got.plt) } .got : { *(.got) } .plt : { *(.plt) *(.plt.*) } .rela.dyn : { *(.rela.*) } .data : { *(.data) } .bss : { *(.bss) } /DISCARD/ : { *(.dynamic) *(.dynsym) *(.dynstr) *(.dynbss) *(.hash) *(.gnu.hash) *(.gnu.version*) *(.note.*) *(.eh_frame) *(.sframe) *(.data.rel.ro) *(.interp) *(.comment) } }",
    );
    for linker in [std::path::PathBuf::from("ld"), bald_bfd_executable()] {
        for mode in ["-pie", "-shared"] {
            let out = uncached(&linker)
                .args([mode, "--no-dynamic-linker", "--orphan-handling=error", "-T"])
                .arg(&script)
                .input_output(&object, t.path("out"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{linker:?} {mode}: {out:?}");
            assert!(!String::from_utf8_lossy(&out.stderr).contains("orphan section"), "{out:?}");
        }
    }
}

/// A script without `.bss` left copied variables behind `.tbss`, among the
/// sections the loader makes read-only, and the program crashed on its first
/// write. GNU ld makes `.dynbss` in its first object with no ELF type, so it
/// follows `.got.plt`, which has none either, and the program's own `.bss`
/// follows it, even where nothing is copied and `.dynbss` stays empty.
/// PowerPC's `.plt` counts as one more `.bss`.
#[test]
fn copied_variables_without_a_bss_description_stay_writable() {
    let script = "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .interp : { *(.interp) } .text : { *(.text) }\n\
         . = DATA_SEGMENT_ALIGN(0x10000, 0x1000); .tdata : { *(.tdata) } .tbss : { *(.tbss) }\n\
         .dynamic : { *(.dynamic) } .got : { *(.got) } . = DATA_SEGMENT_RELRO_END(0, .);\n\
         .got.plt : { *(.got.plt) } .plt : { *(.plt) } .data : { *(.data) } }\n";
    let library = ".data\n.globl v\n.type v, %object\n.size v, 4\nv: .long 1\n\
                   .text\n.globl f\n.type f, %function\nf: .long 0\n";
    let own = ".data\nd: .long 7\n.bss\nc: .space 4\n.section .tbss, \"awT\", @nobits\ne: .space 4\n";
    let got = "movq v@GOTPCREL(%rip), %rax\ncall f@plt\n.long d, c, e@tpoff\n";
    let x86 = "movl v(%rip), %eax\ncall f@plt\n.long d, c, e@tpoff\n";
    let ppc = "lis 3, v@ha\nlwz 3, v@l(3)\nbl f\n.long d, c\naddi 3, 2, e@tprel@l\n";
    let first_bss = ".bss\nz: .space 4\n.text\n.long z\n";
    let x86_order = [".tbss", ".dynamic", ".got.plt", ".dynbss", ".bss", ".plt", ".data"];
    let got_order = [".tbss", ".dynamic", ".got", ".got.plt", ".bss", ".plt", ".data"];
    let ppc_order = [".tbss", ".dynamic", ".plt", ".bss", ".dynbss", ".data"];
    for (prefix, emulation, jump, code, first, order) in [
        ("x86_64-linux-gnu-", "elf_x86_64", "jmp", x86, "", &x86_order[..]),
        ("x86_64-linux-gnu-", "elf_x86_64", "jmp", got, "", &got_order[..]),
        ("powerpc-linux-gnu-", "elf32ppclinux", "b", ppc, first_bss, &ppc_order[..]),
    ] {
        let assembler = format!("{prefix}as");
        if Command::new(&assembler).arg("--version").output().is_err() {
            continue;
        }
        let t = TestDir::new();
        t.write("script.ld", script);
        for (name, source) in [
            ("start", format!(".text\n.globl _start\n_start: {jump} use\n{first}")),
            ("use", format!(".text\n.globl use\nuse:\n{code}{own}")),
            ("lib", library.to_owned()),
        ] {
            let source = t.write(&format!("{name}.s"), &source);
            Command::new(&assembler).input_output(&source, t.path(&format!("{name}.o"))).checked_output();
        }
        let link = |linker: &std::path::Path, args: &[&str]| {
            let mut command = Command::new(linker);
            command.current_dir(t.path("")).env("BALD_CACHE", "0").args(["-m", emulation]).args(args).checked_output();
        };
        let bald = bald_bfd_executable();
        link(&bald, &["-shared", "lib.o", "-o", "lib.so"]);
        for linker in [bald, format!("{prefix}ld").into()] {
            if Command::new(&linker).arg("--version").output().is_err() {
                continue;
            }
            link(
                &linker,
                &["--gc-sections", "-e", "_start", "-T", "script.ld", "start.o", "use.o", "lib.so", "-o", "out"],
            );
            let sections = elf_tools::readelf_stdout(&["-SW"], &t.path("out"));
            let names: Vec<_> = sections
                .lines()
                .filter_map(|line| line.split_once("] ")?.1.split_whitespace().next())
                .filter(|name| order.contains(name) || *name == ".dynbss")
                .collect();
            assert_eq!(names, order, "{linker:?}\n{sections}");
        }
    }
}
