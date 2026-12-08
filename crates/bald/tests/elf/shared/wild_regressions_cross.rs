//! Cross-architecture reproducers from open Wild linker issues
//! (github.com/wild-linker/wild), run against Bald. Most are relocations whose
//! instruction window runs past the end of a short section: Wild panicked on
//! them, and Bald must link them or reject them cleanly.

use super::*;

fn clang_targets(target: &str) -> bool {
    let Ok(probe) = tempfile::tempdir() else {
        return false;
    };
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(["-c", "-x", "assembler", "/dev/null", "-o"])
        .arg(probe.path().join("probe.o"))
        .output()
        .is_ok_and(|out| out.status.success())
}

fn assemble(t: &TestDir, target: &str, name: &str, source: &str) -> PathBuf {
    compile_with(t, "clang", &[&format!("--target={target}")], name, source)
}

fn link_object(object: &Path, emulation: &str, args: &[&str]) -> Output {
    let out = object.with_extension("out");
    Command::new(bald_bfd_executable())
        .args(["-m", emulation])
        .args(args)
        .arg(object)
        .arg("-o")
        .arg(out)
        .output()
        .unwrap()
}

/// The link either succeeds or fails with an ordinary diagnostic.
#[track_caller]
fn assert_clean(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        matches!(out.status.code(), Some(0 | 1)) && !stderr.contains("panicked"),
        "{what}: {:?}\n{stderr}",
        out.status
    );
}

/// Assemble `source(len)` for each `len` and link it statically.
fn check_lengths(target: &str, emulation: &str, label: &str, lengths: &[usize], source: impl Fn(usize) -> String) {
    for &len in lengths {
        let t = TestDir::new();
        let text = source(len);
        let object = assemble(&t, target, "case.s", &text);
        for mode in ["-static", "-pie", "-shared"] {
            assert_clean(
                &link_object(&object, emulation, &[mode, "-e", "_start"]),
                &format!("{label} len {len} {mode}\n{text}"),
            );
        }
    }
}

/// Wild #3003: bit-masked instruction relocations panicked when fewer than
/// four bytes of the instruction were in the section.
#[test]
fn wild_3003_masked_instruction_relocations_in_short_sections() {
    let cases = [
        ("aarch64-linux-gnu", "aarch64linux", "R_AARCH64_ADR_PREL_PG_HI21"),
        ("aarch64-linux-gnu", "aarch64linux", "R_AARCH64_CALL26"),
        ("riscv64-linux-gnu", "elf64lriscv", "R_RISCV_JAL"),
        ("riscv64-linux-gnu", "elf64lriscv", "R_RISCV_BRANCH"),
        ("loongarch64-linux-gnu", "elf64loongarch", "R_LARCH_B26"),
        ("powerpc64le-linux-gnu", "elf64lppc", "R_PPC64_REL24"),
    ];
    for (target, emulation, relocation) in cases {
        if !clang_targets(target) {
            eprintln!("skipping {target}");
            continue;
        }
        check_lengths(target, emulation, relocation, &[1, 2, 3, 4], |len| {
            format!(
                ".section .text,\"ax\",@progbits\n.globl _start\n_start:\n.space {len}, 0\n.reloc _start, {relocation}, _start\n"
            )
        });
    }
}

/// Wild #3004: RISC-V and LoongArch ADD/SUB relocations panicked when their
/// field was one byte shorter than the relocation width. A full-width field
/// must link, except for R_LARCH_ADD24/SUB24, which LLD 23 does not support
/// either ("unknown relocation") and Bald refuses cleanly.
/// (clang target, emulation, [(relocation, field width)]).
type FieldCases = [(&'static str, &'static str, &'static [(&'static str, usize)]); 2];

#[test]
fn wild_3004_add_sub_relocations_on_undersized_fields() {
    let cases: FieldCases = [
        (
            "riscv64-linux-gnu",
            "elf64lriscv",
            &[
                ("R_RISCV_ADD16", 2),
                ("R_RISCV_ADD32", 4),
                ("R_RISCV_ADD64", 8),
                ("R_RISCV_SUB16", 2),
                ("R_RISCV_SUB32", 4),
                ("R_RISCV_SUB64", 8),
            ],
        ),
        (
            "loongarch64-linux-gnu",
            "elf64loongarch",
            &[
                ("R_LARCH_ADD16", 2),
                ("R_LARCH_ADD24", 3),
                ("R_LARCH_ADD32", 4),
                ("R_LARCH_ADD64", 8),
                ("R_LARCH_SUB16", 2),
                ("R_LARCH_SUB24", 3),
                ("R_LARCH_SUB32", 4),
                ("R_LARCH_SUB64", 8),
            ],
        ),
    ];
    for (target, emulation, relocations) in cases {
        if !clang_targets(target) {
            eprintln!("skipping {target}");
            continue;
        }
        for &(relocation, width) in relocations {
            for len in [width - 1, width] {
                let t = TestDir::new();
                let source = format!(
                    ".section .data,\"aw\",@progbits\n.globl field\nfield:\n.space {len}, 0\n.reloc field, {relocation}, field\n"
                );
                let object = assemble(&t, target, "case.s", &source);
                let out = link_object(&object, emulation, &["-static", "-e", "field"]);
                assert_clean(&out, &format!("{relocation} in {len} bytes"));
                if len == width && !matches!(relocation, "R_LARCH_ADD24" | "R_LARCH_SUB24") {
                    assert_eq!(out.status.code(), Some(0), "{relocation}: {}", String::from_utf8_lossy(&out.stderr));
                }
            }
        }
    }
}

/// Wild #3002: AArch64 TLS relaxations rewrote instructions past the end of a
/// truncated section.
#[test]
fn wild_3002_aarch64_tls_relaxations_in_short_sections() {
    if !clang_targets("aarch64-linux-gnu") {
        return;
    }
    let relocations = [
        "R_AARCH64_TLSDESC_ADR_PAGE21",
        "R_AARCH64_TLSDESC_LD64_LO12",
        "R_AARCH64_TLSDESC_ADD_LO12",
        "R_AARCH64_TLSDESC_CALL",
        "R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21",
        "R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC",
        "R_AARCH64_TLSGD_ADR_PAGE21",
        "R_AARCH64_TLSGD_ADD_LO12_NC",
    ];
    for relocation in relocations {
        check_lengths("aarch64-linux-gnu", "aarch64linux", relocation, &[1, 2, 3, 4], |len| {
            format!(
                ".section .text,\"ax\",@progbits\n.globl _start\n_start:\n.space {len}, 0\n.reloc _start, {relocation}, tlsvar\n\
                 .section .tbss,\"awT\",@nobits\n.hidden tlsvar\n.type tlsvar,@tls_object\ntlsvar:\n.zero 8\n"
            )
        });
    }
}

/// Wild #2992: a RISC-V CALL whose JALR half is missing; #2986: the same for
/// LoongArch CALL36. Relaxation recorded a deletion past the section end.
#[test]
fn wild_2992_2986_call_pairs_missing_their_second_instruction() {
    let cases = [
        (
            "riscv64-linux-gnu",
            "elf64lriscv",
            ".option norvc\n",
            ".word 0x00000097\n",
            ".word 0x000080e7\n",
            ".reloc _start, R_RISCV_CALL_PLT, target\n.reloc _start, R_RISCV_RELAX\n",
            ".word 0x00008067\n",
        ),
        (
            "loongarch64-linux-gnu",
            "elf64loongarch",
            "",
            ".word 0x1e000001\n",
            ".word 0x4c000021\n",
            ".reloc _start, R_LARCH_CALL36, target\n.reloc _start, R_LARCH_RELAX\n",
            ".word 0x4c000020\n",
        ),
    ];
    for (target, emulation, prologue, first, second, relocs, ret) in cases {
        if !clang_targets(target) {
            eprintln!("skipping {target}");
            continue;
        }
        for complete in [true, false] {
            let t = TestDir::new();
            let source = format!(
                "{prologue}.section .text,\"ax\",@progbits\n.globl _start\n_start:\n{first}{}{relocs}\
                 .section .text.target,\"ax\",@progbits\n.type target,@function\ntarget:\n{ret}",
                if complete { second } else { "" }
            );
            let object = assemble(&t, target, "call.s", &source);
            for mode in ["-static", "-pie", "-shared"] {
                let out = link_object(&object, emulation, &[mode, "-e", "_start"]);
                assert_clean(&out, &format!("{target} complete={complete} {mode}\n{source}"));
                if complete && mode == "-static" {
                    assert_eq!(out.status.code(), Some(0), "{target}: {}", String::from_utf8_lossy(&out.stderr));
                }
            }
        }
    }
}

/// Wild #2991: R_RISCV_ALIGN claimed more padding than its section held.
#[test]
fn wild_2991_riscv_align_padding_past_section_end() {
    if !clang_targets("riscv64-linux-gnu") {
        return;
    }
    for (tail, addend) in [(8, 6), (4, 6), (8, 76), (0, 6)] {
        let t = TestDir::new();
        let source = format!(
            ".option push\n.option norvc\n.section .text,\"ax\",@progbits\n.globl _start\n_start:\n.word 0x00158513\n.space {tail}, 0\n.reloc _start + 4, R_RISCV_ALIGN, {addend}\n.option pop\n"
        );
        let object = assemble(&t, "riscv64-linux-gnu", "align.s", &source);
        let out = link_object(&object, "elf64lriscv", &["-static", "-e", "_start"]);
        assert_clean(&out, &format!("tail {tail} addend {addend}"));
    }
}

/// Wild #2993: RISC-V TLSDESC relocations were unwrapped as unsupported and
/// the linker panicked; LLD and mold link them.
#[test]
fn wild_2993_riscv_tlsdesc_relocations() {
    if !clang_targets("riscv64-linux-gnu") {
        return;
    }
    let t = TestDir::new();
    let flags =
        ["--target=riscv64-linux-gnu", "-O2", "-fPIC", "-mtls-dialect=desc", "-ffreestanding", "-fno-stack-protector"];
    let src = t.path("tls.c");
    std::fs::write(&src, "__thread int tls_var __attribute__((tls_model(\"global-dynamic\"))) = 40;\nint _start(void) { return tls_var; }\n").unwrap();
    let object = t.path("tls.o");
    let compiled = Command::new("clang").args(flags).arg("-c").arg(&src).arg("-o").arg(&object).output().unwrap();
    if !compiled.status.success() {
        eprintln!("skipping: clang has no RISC-V TLSDESC dialect");
        return;
    }
    // binutils before 2.43 prints these as "unrecognized: 3e"; LLVM's
    // readelf knows them whenever clang can emit them.
    if let Ok(out) = Command::new("llvm-readelf").arg("-rW").arg(&object).output() {
        assert!(String::from_utf8_lossy(&out.stdout).contains("R_RISCV_TLSDESC_HI20"));
    }
    let out = link_object(&object, "elf64lriscv", &["-static", "-e", "_start"]);
    assert_success(&out);
    let out = link_object(&object, "elf64lriscv", &["-shared"]);
    assert_success(&out);
}

/// Wild #3015: R_RISCV_CALL/RELAX pairs listed out of offset order panicked
/// while writing the relaxed section.
#[test]
fn wild_3015_riscv_out_of_order_relaxation_relocations() {
    if !clang_targets("riscv64-linux-gnu") {
        return;
    }
    let t = TestDir::new();
    let source = ".option norvc\n.section .text,\"ax\",@progbits\n.globl _start\n_start:\n\
                  .4byte 0x00000097\n.4byte 0x000080e7\n.4byte 0x00000097\n.4byte 0x000080e7\ntarget:\nret\n\
                  .reloc _start + 8, R_RISCV_CALL, target\n.reloc _start + 8, R_RISCV_RELAX\n\
                  .reloc _start, R_RISCV_CALL, target\n.reloc _start, R_RISCV_RELAX\n";
    let src = t.path("repro.s");
    std::fs::write(&src, source).unwrap();
    let object = t.path("repro.o");
    // GNU as keeps the .reloc order; clang may sort it.
    let gnu = Command::new("riscv64-linux-gnu-as")
        .args(["-march=rv64gc", "-mabi=lp64d"])
        .arg(&src)
        .arg("-o")
        .arg(&object)
        .output()
        .is_ok_and(|out| out.status.success());
    if !gnu {
        assemble(&t, "riscv64-linux-gnu", "repro.s", source);
    }
    assert_success(&link_object(&object, "elf64lriscv", &["-static", "-e", "_start"]));
}

/// Wild #3016: a RISC-V PCREL_HI20 against the section symbol of a SHF_MERGE
/// string section panicked in string merging under --gc-sections.
#[test]
fn wild_3016_riscv_section_symbol_relocation_into_merged_strings() {
    if !clang_targets("riscv64-linux-gnu") {
        return;
    }
    let entry_source = ".option norvc\n.text\n.globl _start\n_start:\ncall graph_relay\n";
    for addend in 0..=10 {
        let t = TestDir::new();
        let entry = assemble(&t, "riscv64-linux-gnu", "entry.s", entry_source);
        let relay = assemble(
            &t,
            "riscv64-linux-gnu",
            "relay.s",
            &format!(
                ".option norvc\n.section .rodata.str1.1,\"aMS\",@progbits,1\n.ascii \"xy\\0\\0hello\\0\\0\"\n\
                 .text\n.globl graph_relay\ngraph_relay:\n.Lhi:\n.4byte 0x00000517\n.4byte 0x00050513\n.4byte 0x00008067\n\
                 .reloc .Lhi, R_RISCV_PCREL_HI20, .rodata.str1.1 + {addend}\n.reloc .Lhi, R_RISCV_RELAX\n\
                 .reloc .Lhi + 4, R_RISCV_PCREL_LO12_I, .Lhi\n.reloc .Lhi + 4, R_RISCV_RELAX\n"
            ),
        );
        let out = Command::new(bald_bfd_executable())
            .args(["-m", "elf64lriscv", "-static", "--gc-sections", "-e", "_start"])
            .arg(&entry)
            .arg(&relay)
            .arg("-o")
            .arg(t.path("out"))
            .output()
            .unwrap();
        assert_success(&out);
    }
}

/// Wild #3119: RISC-V relaxation broke a GCC aligned(8) function when rv64gc
/// and rv64g objects were mixed.
#[test]
fn wild_3119_riscv_relaxation_keeps_function_alignment_across_rvc_and_non_rvc() {
    let gcc = "riscv64-linux-gnu-gcc";
    if !Command::new(gcc).arg("--version").output().is_ok_and(|out| out.status.success()) {
        return;
    }
    let t = TestDir::new();
    let a = compile_with(
        &t,
        gcc,
        &["-march=rv64gc", "-mabi=lp64d", "-O2", "-mrelax"],
        "a.c",
        "__attribute__((noinline, aligned(4))) void x1(void) {}\n",
    );
    let b = compile_with(
        &t,
        gcc,
        &["-march=rv64g", "-mabi=lp64d", "-O2", "-mrelax"],
        "b.c",
        "__attribute__((noinline)) void b_pad(void) {}\n__attribute__((noinline, aligned(8))) void x2(void) {}\n",
    );
    let driver = compile_with(
        &t,
        gcc,
        &["-march=rv64gc", "-mabi=lp64d", "-O2", "-mrelax"],
        "driver.c",
        "void x1(void);\nvoid x2(void);\nint main(void) { x1(); x2(); return ((unsigned long)x1 % 4 == 0 && (unsigned long)x2 % 8 == 0) ? 0 : 1; }\n",
    );
    let program = t.path("prog");
    output_ok(
        with_bald(gcc, &t).args(["-mabi=lp64d", "-no-pie"]).arg(&a).arg(&b).arg(&driver).arg("-o").arg(&program),
        gcc,
    );
    let symbols = readelf_ok(&["-sW"], &program);
    for (name, align) in [("x1", 4), ("x2", 8)] {
        let address = symbols
            .lines()
            .find_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields.len() >= 8 && fields[7] == name).then(|| u64::from_str_radix(fields[1], 16).unwrap())
            })
            .unwrap_or_else(|| panic!("{name} missing: {symbols}"));
        assert_eq!(address % align, 0, "{name} at {address:#x}");
    }
    for qemu in ["qemu-riscv64", "qemu-riscv64-static"] {
        if let Ok(out) = Command::new(qemu).args(["-L", "/usr/riscv64-linux-gnu"]).arg(&program).output() {
            assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
            break;
        }
    }
}

/// Wild #3128: `-r` of duplicate compiler-generated C++ COMDATs failed on
/// RISC-V and AArch64 ("Symbol is in a section that we didn't load").
#[test]
fn wild_3128_relocatable_link_of_duplicate_comdat_on_riscv_and_aarch64() {
    for cxx in ["riscv64-linux-gnu-g++", "aarch64-linux-gnu-g++"] {
        if !Command::new(cxx).arg("--version").output().is_ok_and(|out| out.status.success()) {
            continue;
        }
        let t = TestDir::new();
        let comdat = "inline __attribute__((noinline)) int comdat_value() { return 42; }\n";
        let left = compile_with(
            &t,
            cxx,
            &["-O2", "-fPIC"],
            "left.cc",
            &format!("{comdat}extern \"C\" void *left() {{ return (void *)&comdat_value; }}\n"),
        );
        let right = compile_with(
            &t,
            cxx,
            &["-O2", "-fPIC"],
            "right.cc",
            &format!("{comdat}extern \"C\" void *right() {{ return (void *)&comdat_value; }}\n"),
        );
        let direct = t.path("direct.so");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-shared"]).arg(&left).arg(&right).arg("-o").arg(&direct), cxx);
        let partial = t.path("partial.o");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-r"]).arg(&left).arg(&right).arg("-o").arg(&partial), cxx);
        let from_partial = t.path("partial.so");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-shared"]).arg(&partial).arg("-o").arg(&from_partial), cxx);
        let symbols = readelf_ok(&["-sW"], &partial);
        assert!(symbols.contains("_Z12comdat_valuev"), "{cxx}: {symbols}");
    }
}
