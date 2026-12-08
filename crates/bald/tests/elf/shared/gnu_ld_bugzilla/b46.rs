//! Batch b46: GNU ld PRs 34442-34796.

use super::*;

/// The ELF64 little-endian section headers of `bytes`: (header offset, name, type).
fn b46_sections(bytes: &[u8]) -> Vec<(usize, String, u32)> {
    let word = |at: usize, len: usize| bytes[at..at + len].iter().rev().fold(0usize, |v, b| v << 8 | usize::from(*b));
    let (shoff, shentsize, shnum, shstrndx) = (word(0x28, 8), word(0x3a, 2), word(0x3c, 2), word(0x3e, 2));
    let strtab = word(shoff + shstrndx * shentsize + 24, 8);
    (0..shnum)
        .map(|i| {
            let header = shoff + i * shentsize;
            let name_at = strtab + word(header, 4);
            let end = bytes[name_at..].iter().position(|&b| b == 0).unwrap();
            (header, String::from_utf8_lossy(&bytes[name_at..name_at + end]).into_owned(), word(header + 4, 4) as u32)
        })
        .collect()
}

/// Overwrite the little-endian `len`-byte field at `at`.
fn b46_put(bytes: &mut [u8], at: usize, len: usize, value: u64) {
    bytes[at..at + len].copy_from_slice(&value.to_le_bytes()[..len]);
}

/// The value of the symbol `name` in `readelf -sW` output.
fn b46_symbol_value(symbols: &str, name: &str) -> Option<u64> {
    symbols
        .lines()
        .find(|line| line.split_whitespace().last() == Some(name))
        .map(|line| u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap())
}

/// PR ld/34444: fuzzed objects crashed elf_x86_64_relocate_section; the fix
/// made GOT relocations in non-allocated, non-debugging sections an error.
/// Checks that such a relocation in a note-like section is a clean error.
#[test]
fn pr_34444_got_relocation_in_non_alloc_section_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "n.s",
        ".text\n.globl _start\n_start: ret\n.section .note.x,\"\",@progbits\n.quad x@GOTPCREL\n.data\nx: .long 1\n",
    );
    rejected(&ld(&[], &[&object], &t.path("exe")));
    rejected(&ld(&["-shared"], &[&object], &t.path("lib.so")));
}

/// PR ld/34448: __start_/__stop_ of an SHF_EXCLUDE section reached through
/// the GOT crashed a shared link (NULL output section in allocate_dynrelocs).
/// Checks the link does not crash and, if the symbols are defined, they
/// delimit an empty range (the excluded contents are not in the output).
#[test]
fn pr_34448_start_stop_of_excluded_section_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".text\n.globl f\nf: movq __start_foo@GOTPCREL(%rip), %rax\nmovq __stop_foo@GOTPCREL(%rip), %rax\nret\n\
         .section foo,\"ae\",@progbits\n.quad 1\n",
    );
    for args in [&["-shared"][..], &["-shared", "--gc-sections"]] {
        let lib = t.path("lib.so");
        let out = ld(args, &[&object], &lib);
        no_crash(&out);
        if !out.status.success() {
            continue;
        }
        let symbols = readelf_stdout(&["-sW"], &lib);
        let (start, stop) = (b46_symbol_value(&symbols, "__start_foo"), b46_symbol_value(&symbols, "__stop_foo"));
        assert_eq!(start, stop, "{args:?}: excluded section must not span bytes:\n{symbols}");
    }
}

/// PR ld/34449: a PE/x86-64 COFF object with a common symbol in an ELF `-r`
/// link segfaulted in elf_x86_64_common_section_index. Checks no crash.
#[test]
fn pr_34449_coff_common_symbol_in_elf_relocatable_link() {
    if !elf_x86_64_host() || !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "x86_64-w64-mingw32-as", &[], "c.s", "\t.comm c,8,3\n\t.text\n\t.globl f\nf: ret\n");
    no_crash(&ld(&["-r"], &[&object], &t.path("r.o")));
    no_crash(&ld(&["-m", "elf_x86_64", "-r"], &[&object], &t.path("r2.o")));
}

/// PR ld/34450: an SHF_LINK_ORDER section whose sh_link is 0 segfaulted in
/// elf_orphan_compatible during `-r` when another input had a properly linked
/// section of the same name. Checks no crash, and both contributions survive.
#[test]
fn pr_34450_link_order_section_without_link_in_relocatable_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = gas(
        &t,
        "as",
        &[],
        "a.s",
        ".text\n.globl _start\n_start: ret\n.section .foo,\"ao\",@progbits,.text\n.byte 1,2,3\n",
    );
    let b = gas(&t, "as", &[], "b.s", ".text\n.globl g\ng: ret\n.section .foo,\"ao\",@progbits,.text\n.byte 5\n");
    let mut bytes = std::fs::read(&a).unwrap();
    for (header, name, _) in b46_sections(&bytes) {
        if name == ".foo" {
            b46_put(&mut bytes, header + 40, 4, 0);
        }
    }
    std::fs::write(&a, &bytes).unwrap();
    for inputs in [[&a, &b], [&b, &a]] {
        let out_path = t.path("r.o");
        let out = ld(&["-r"], &inputs.map(|p| p.as_path()), &out_path);
        no_crash(&out);
        if out.status.success() {
            let dump = objdump(&["-s", "-j", ".foo"], &out_path);
            // Either merged or kept as two `.foo` sections, as `-r` may.
            let bytes: String = dump.lines().filter(|l| l.starts_with(" 0")).map(|l| &l[6..14]).collect();
            assert!(bytes.contains("010203") && bytes.contains("05"), "{dump}");
        }
    }
}

/// PR ld/34489: on SH, a hidden absolute symbol stored as a word in a shared
/// library got an R_SH_RELATIVE relocation, making it load-address relative.
/// Checks the word holds the absolute value with no relative relocation.
#[test]
fn pr_34489_sh_hidden_absolute_symbol_in_shared_library() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "sh4-linux-gnu-as", &[], "a.s", "\t.data\n\t.long abssym\n");
    write(&t, "abs.t", "PROVIDE_HIDDEN(abssym = 0x8c000000);\n");
    let lib = t.path("lib.so");
    let script = t.path("abs.t");
    assert_success(&ld(&["-shared"], &[&object, &script], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains("R_SH_RELATIVE"), "{relocs}");
    let data = objdump(&["-s", "-j", ".data"], &lib);
    assert!(data.contains(" 0000008c "), "{data}");
}

/// PR ld/34525: a BTI long-branch veneer to a target defined by a linker
/// script PROVIDE (or living in a non-code section) segfaulted in
/// elfNN_aarch64_stub_name. Checks the PROVIDE case links and runs under
/// BTI enforcement (the indirect branch lands on a BTI pad), and the
/// non-code-section case does not crash.
#[test]
fn pr_34525_aarch64_bti_veneer_to_script_defined_target() {
    if !have(&["aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let caller = |target: &str, far_flags: &str| {
        format!(
            "\t.section .text.caller, \"ax\", @progbits\n\t.global _start\n_start:\n\tbti c\n\tbl {target}\n\
             \tmov x8, #93\n\tsvc #0\n\t.section .far, \"{far_flags}\", @progbits\n\t.global far_target\n\
             far_target:\n\tmov x0, #42\n\tret\n"
        )
    };
    write(
        &t,
        "r.lds",
        "ENTRY(_start)\nSECTIONS {\n  . = 0x400000;\n  .text.caller : { *(.text.caller) }\n\
         . = 0x400000 + 0x9000000;\n  .text.far : { *(.far) }\n}\nPROVIDE(alias_target = far_target);\n",
    );
    let script = t.path("r.lds");
    let script = script.to_str().unwrap();
    let alias = gas(&t, "aarch64-linux-gnu-as", &[], "alias.s", &caller("alias_target", "ax"));
    let exe = t.path("alias");
    assert_success(&ld(&["-z", "force-bti", "-T", script], &[&alias], &exe));
    let run = Command::new("qemu-aarch64-static").args(["-cpu", "max"]).arg(&exe).output().unwrap();
    assert_eq!(run.status.code(), Some(42), "{run:?}");
    let data = gas(&t, "aarch64-linux-gnu-as", &[], "data.s", &caller("far_target", "a"));
    no_crash(&ld(&["-z", "force-bti", "-T", script], &[&data], &t.path("data")));
}

/// PR ld/34585: a regular STT_NOTYPE, size-0 definition overriding a weak
/// STT_FUNC/STT_OBJECT definition (from a DSO or an earlier object) kept the
/// weak one's type and size. Checks the output symbol keeps the selected
/// definition's type and size.
#[test]
fn pr_34585_overriding_definition_keeps_its_own_type_and_size() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let crti = gas(&t, "as", &[], "crti.s", "\t.section .fini,\"ax\",@progbits\n\t.globl _fini\n_fini:\n\tpush %rax\n");
    let crtn = gas(&t, "as", &[], "crtn.s", "\t.section .fini,\"ax\",@progbits\n\tpop %rax\n\tret\n");
    let weak = gas(
        &t,
        "as",
        &[],
        "w.s",
        "\t.text\n\t.weak _fini\n\t.type _fini,@function\n_fini:\n\tnop;nop;nop;nop;ret\n\t.size _fini,5\n",
    );
    let libw = t.path("libw.so");
    assert_success(&ld(&["-shared"], &[&weak], &libw));
    let out = t.path("out.so");
    assert_success(&ld(&["-shared"], &[&crti, &libw, &crtn], &out));
    let symbols = readelf_stdout(&["-sW", "--dyn-syms"], &out);
    for line in symbols.lines().filter(|line| line.ends_with(" _fini")) {
        let fields: Vec<_> = line.split_whitespace().collect();
        assert_eq!((fields[2], fields[3]), ("0", "NOTYPE"), "{symbols}");
    }

    let weak_data = gas(&t, "as", &[], "wv.s", "\t.data\n\t.weak v\n\t.type v,@object\nv: .quad 0\n\t.size v,8\n");
    let strong = gas(&t, "as", &[], "sv.s", "\t.data\n\t.globl v\nv: .long 1\n");
    let lib = t.path("v.so");
    assert_success(&ld(&["-shared"], &[&weak_data, &strong], &lib));
    let symbols = readelf_stdout(&["-sW", "--dyn-syms"], &lib);
    for line in symbols.lines().filter(|line| line.ends_with(" v")) {
        let fields: Vec<_> = line.split_whitespace().collect();
        assert_eq!((fields[2], fields[3]), ("0", "NOTYPE"), "{symbols}");
    }
}

/// PR ld/34605: GNU ld's `--pdb` wrote a DBI file-info substream not padded
/// to four bytes, which LLVM's PDB reader rejects as corrupt. Checks that
/// llvm-pdbutil reads modules and files for several source-name lengths.
#[test]
fn pr_34605_pdb_dbi_file_info_substream_is_readable() {
    if !have(&["clang", "llvm-pdbutil"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-target", "x86_64-w64-mingw32", "-gcodeview", "-g"];
    let start = cc(&t, "clang", &flags, "s.c", "int f_a(void);\nvoid start(void) { f_a(); }\n");
    let mut inputs = vec![start];
    for name in ["a", "bb", "ccc", "dddd"] {
        inputs.push(cc(&t, "clang", &flags, &format!("{name}.c"), &format!("int f_{name}(void) {{ return 0; }}\n")));
        let pdb = t.path(&format!("m{}.pdb", inputs.len()));
        let refs: Vec<&Path> = inputs.iter().map(PathBuf::as_path).collect();
        let pdb_arg = format!("--pdb={}", pdb.display());
        let exe = t.path(&format!("m{}.exe", inputs.len()));
        assert_success(&ld(&["-m", "i386pep", "-e", "start", &pdb_arg], &refs, &exe));
        let dump = Command::new("llvm-pdbutil").args(["dump", "--modules", "--files"]).arg(&pdb).output().unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&dump.stdout), String::from_utf8_lossy(&dump.stderr));
        assert!(dump.status.success() && !text.contains("corrupt"), "{name}: {text}");
        assert!(text.contains(&format!("{name}.c")), "{name}: {text}");
    }
}

/// PR ld/34681: linking clang-compiled AArch64 objects left a `$d` mapping
/// symbol (from a merged-away CIE) below the start of the output `.eh_frame`.
/// Checks every symbol attached to `.eh_frame` lies within the section.
#[test]
fn pr_34681_aarch64_eh_frame_mapping_symbols_stay_in_section() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-target", "aarch64-linux-gnu", "-O2"];
    let objects: Vec<PathBuf> = (0..3)
        .map(|i| cc(&t, "clang", &flags, &format!("t{i}.c"), &format!("int f{i}(int x) {{ return x + {i}; }}\n")))
        .collect();
    let refs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
    let lib = t.path("repro.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared"], &refs, &lib));
    let sections = readelf_stdout(&["-SW"], &lib);
    let line = sections.lines().find(|line| line.contains(" .eh_frame ")).expect("no .eh_frame");
    let index = line.split(']').next().unwrap().trim_start().trim_start_matches('[').trim().to_owned();
    let fields: Vec<_> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    let addr = u64::from_str_radix(fields[2], 16).unwrap();
    let size = u64::from_str_radix(fields[4], 16).unwrap();
    let symbols = readelf_stdout(&["-sW"], &lib);
    for sym in symbols.lines() {
        let f: Vec<_> = sym.split_whitespace().collect();
        if f.len() >= 8 && f[6] == index {
            let value = u64::from_str_radix(f[1], 16).unwrap();
            assert!((addr..=addr + size).contains(&value), "{sym} outside .eh_frame {addr:#x}+{size:#x}");
        }
    }
}

/// PR ld/34711: `ld -r` (or `-i`) given an executable as input hit an
/// internal error in cmdline_check_object_only_section. Checks a clean error.
#[test]
fn pr_34711_executable_as_relocatable_input_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "t.s", ".globl _start\n_start: mov $60, %eax\nxor %edi, %edi\nsyscall\n");
    let exe = t.path("test");
    assert_success(&ld(&[], &[&object], &exe));
    for flag in ["-r", "-i"] {
        rejected(&ld(&[flag], &[&exe], &t.path("out.o")));
    }
}

/// PR ld/34787: an ARM R_ARM_ABS32 against symbol 0 in `.data`, linked as a
/// PIE with --emit-relocs, hit an internal error in elf32_arm_add_dynreloc.
/// Checks the link succeeds (the word is absolute; no relative fixup needed).
#[test]
fn pr_34787_arm_abs32_against_null_symbol_in_pie() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "a.s",
        "\t.text\n\t.globl _start\n_start:\n\t.word 0\n\t.data\n\t.reloc ., R_ARM_ABS32, 0\n\t.word 0\n\t.word 0\n",
    );
    let out = t.path("out");
    let args = ["-m", "armelf_linux_eabi", "-pie", "--no-dynamic-linker", "--emit-relocs", "--build-id=none"];
    assert_success(&ld(&args, &[&object], &out));
    let relocs = readelf_stdout(&["-rW"], &out);
    assert!(!relocs.contains("R_ARM_RELATIVE"), "{relocs}");
}

/// PR ld/34791: `-r` computed a common symbol's alignment as `1 << power` in
/// a 32-bit int, so 2^40 became 0x100 and 2^63 became 0xffffffff80000000.
/// Checks both alignments survive a relocatable link.
#[test]
fn pr_34791_large_common_alignment_survives_relocatable_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "c.s", "\t.comm big,4,1099511627776\n\t.comm huge,4,9223372036854775808\n");
    let out = t.path("r.o");
    assert_success(&ld(&["-r"], &[&object], &out));
    let symbols = readelf_stdout(&["-sW"], &out);
    assert_eq!(b46_symbol_value(&symbols, "big"), Some(1 << 40), "{symbols}");
    assert_eq!(b46_symbol_value(&symbols, "huge"), Some(1 << 63), "{symbols}");
}

/// PR ld/34794: rewriting a version-4 CIE (with address/segment size bytes)
/// to add `zR` augmentation for PIC output corrupted it ("Augmentation data
/// too long"). Checks links do not crash and any output's CFI parses cleanly.
#[test]
fn pr_34794_cie_version_4_is_not_corrupted() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "v4.s",
        "\t.section .text.eh0,\"ax\",@progbits\n\t.globl _start\n_start: ret\n\
         \t.section .eh_frame,\"a\",@progbits\ncie: .long cie_end - cie_id\ncie_id: .long 0\n\t.byte 4\n\
         \t.asciz \"\"\n\t.byte 8, 0\n\t.uleb128 1\n\t.sleb128 -8\n\t.uleb128 16\n\t.byte 0x0c, 7, 8\n\
         \t.byte 0x90, 1\ncie_end:\n\t.long fde_end - fde_ptr\nfde_ptr: .long fde_ptr - cie\n\t.quad _start\n\
         \t.quad 1\n\t.byte 0x0e, 8\nfde_end:\n",
    );
    let modes: [&[&str]; 4] = [
        &["--eh-frame-hdr"],
        &["-pie", "--eh-frame-hdr", "-z", "notext"],
        &["-shared", "--eh-frame-hdr", "-z", "notext"],
        &["-r"],
    ];
    for args in modes {
        let out_path = t.path("out");
        let _ = std::fs::remove_file(&out_path);
        let out = ld(args, &[&object], &out_path);
        no_crash(&out);
        if out.status.success() {
            let dump = Command::new("readelf").arg("-wf").arg(&out_path).output().unwrap();
            let text = format!("{}{}", String::from_utf8_lossy(&dump.stdout), String::from_utf8_lossy(&dump.stderr));
            assert!(!text.contains("Augmentation data too long") && !text.contains("Warning"), "{args:?}:\n{text}");
        }
    }
}

/// PR ld/34796: an SHT_GROUP holding only its flags word (no members)
/// segfaulted `ld -r` in bfd_elf_set_group_contents. Checks no crash.
#[test]
fn pr_34796_empty_comdat_group_in_relocatable_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "g.s",
        ".globl _start\n_start: ret\n.section .text.f,\"axG\",@progbits,f,comdat\n.globl f\nf: ret\n",
    );
    let mut bytes = std::fs::read(&object).unwrap();
    for (header, _, kind) in b46_sections(&bytes) {
        if kind == 17 {
            b46_put(&mut bytes, header + 32, 8, 4);
        }
    }
    std::fs::write(&object, &bytes).unwrap();
    let out_path = t.path("r.o");
    let out = ld(&["-r"], &[&object], &out_path);
    no_crash(&out);
    if out.status.success() {
        readelf_stdout(&["-SW"], &out_path);
    }
    no_crash(&ld(&["-e", "_start"], &[&object], &t.path("exe")));
}

/// PR ld/34444: the fix also made a TLS relocation against a non-thread-local
/// symbol an error. Checks that a GOTTPOFF relocation naming an ordinary data
/// symbol is refused rather than resolved to a meaningless TP offset.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34444): Bald links GOTTPOFF against a non-TLS symbol (should be an error)"]
fn pr_34444_tls_relocation_against_non_tls_symbol_is_rejected() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "t.s",
        ".text\n.globl _start\n_start: movq 0(%rip), %rax\n.reloc .-4, R_X86_64_GOTTPOFF, x-4\n\
         movl %fs:(%rax), %eax\nret\n.data\n.globl x\nx: .long 1\n",
    );
    rejected(&ld(&[], &[&object], &t.path("exe")));
    rejected(&ld(&["-shared"], &[&object], &t.path("lib.so")));
}
/// PR ld/34550: a version script listing `fmod` in two version nodes, with
/// `fmod@@GLIBC_2.43` also defined by `.symver`, produced two default
/// versions of `fmod`. Checks the link fails or emits at most one `fmod@@`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34550): Bald emits two default versions fmod@@GLIBC_2.0 and fmod@@GLIBC_2.43"]
fn pr_34550_one_default_version_per_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "fmod.s",
        "\t.text\n\t.type fmod,%function\n\t.globl fmod\nfmod:\n\t.dc.a 0\n\t.type fmod_new,%function\n\
         \t.globl fmod_new\nfmod_new:\n\t.dc.a 0\n\t.symver fmod_new, fmod@@GLIBC_2.43\n",
    );
    write(
        &t,
        "fmod.t",
        "GLIBC_2.0 {\n  global:\n    fmod;\n  local:\n    *;\n};\n\n\
         GLIBC_2.43 {\n  global:\n    fmod;\n  local:\n    *;\n} GLIBC_2.0;\n",
    );
    let script = t.path("fmod.t");
    let lib = t.path("fmod.so");
    let out = ld(&["-shared", "--version-script", script.to_str().unwrap()], &[&object], &lib);
    no_crash(&out);
    if out.status.success() {
        let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
        let defaults = dynsyms.lines().filter(|line| line.contains(" fmod@@")).count();
        assert!(defaults <= 1, "two default versions of fmod:\n{dynsyms}");
    }
}
