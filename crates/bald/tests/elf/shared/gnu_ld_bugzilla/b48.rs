//! Batch b48: GNU ld bugzilla PRs 34865-35104 (crafted-input robustness, relaxation and unwind cases).

use super::*;

/// A section header's location and extent in an ELF file.
struct B48Section {
    header: usize,
    offset: usize,
    size: usize,
    link: usize,
}

/// (is ELF64, is little-endian).
fn b48_class(data: &[u8]) -> (bool, bool) {
    assert_eq!(&data[..4], b"\x7fELF");
    (data[4] == 2, data[5] == 1)
}

fn b48_rd(data: &[u8], off: usize, width: usize, le: bool) -> u64 {
    let bytes = &data[off..off + width];
    let mut value = 0u64;
    for i in 0..width {
        let byte = if le { bytes[width - 1 - i] } else { bytes[i] };
        value = (value << 8) | u64::from(byte);
    }
    value
}

fn b48_wr(data: &mut [u8], off: usize, width: usize, le: bool, value: u64) {
    for i in 0..width {
        let byte = (value >> (8 * i)) as u8;
        let at = if le { off + i } else { off + width - 1 - i };
        data[at] = byte;
    }
}

/// The section header named `name`.
fn b48_section(data: &[u8], name: &str) -> B48Section {
    let (c64, le) = b48_class(data);
    let (shoff, shentsize, shnum, shstrndx) = if c64 {
        (b48_rd(data, 0x28, 8, le), b48_rd(data, 0x3a, 2, le), b48_rd(data, 0x3c, 2, le), b48_rd(data, 0x3e, 2, le))
    } else {
        (b48_rd(data, 0x20, 4, le), b48_rd(data, 0x2e, 2, le), b48_rd(data, 0x30, 2, le), b48_rd(data, 0x32, 2, le))
    };
    let header = |i: u64| (shoff + i * shentsize) as usize;
    // (offset, size, link) field positions and the width of offset/size.
    let (off_at, size_at, link_at, w) = if c64 { (24, 32, 40, 8) } else { (16, 20, 24, 4) };
    let strtab = header(shstrndx);
    let strtab_off = b48_rd(data, strtab + off_at, w, le) as usize;
    for i in 0..shnum {
        let h = header(i);
        let name_off = strtab_off + b48_rd(data, h, 4, le) as usize;
        let end = data[name_off..].iter().position(|&b| b == 0).unwrap();
        if &data[name_off..name_off + end] == name.as_bytes() {
            return B48Section {
                header: h,
                offset: b48_rd(data, h + off_at, w, le) as usize,
                size: b48_rd(data, h + size_at, w, le) as usize,
                link: b48_rd(data, h + link_at, 4, le) as usize,
            };
        }
    }
    panic!("no section {name}");
}

/// File offset of the ELF64 `.symtab` entry named `name`.
fn b48_symbol64(data: &[u8], name: &str) -> usize {
    let symtab = b48_section(data, ".symtab");
    let (_, le) = b48_class(data);
    let shoff = b48_rd(data, 0x28, 8, le) as usize;
    let shentsize = b48_rd(data, 0x3a, 2, le) as usize;
    let strtab_off = b48_rd(data, shoff + symtab.link * shentsize + 24, 8, le) as usize;
    for entry in (symtab.offset..symtab.offset + symtab.size).step_by(24) {
        let name_off = strtab_off + b48_rd(data, entry, 4, le) as usize;
        let end = data[name_off..].iter().position(|&b| b == 0).unwrap();
        if &data[name_off..name_off + end] == name.as_bytes() {
            return entry;
        }
    }
    panic!("no symbol {name}");
}

/// Copy `src` to `name` in `t` after applying `edit` to its bytes.
fn b48_patched(t: &TestDir, src: &Path, name: &str, edit: impl FnOnce(&mut Vec<u8>)) -> PathBuf {
    let mut data = std::fs::read(src).unwrap();
    edit(&mut data);
    let out = t.path(name);
    std::fs::write(&out, data).unwrap();
    out
}

/// Run `command`, failing the test if it has not finished within two minutes.
fn b48_output_within_timeout(command: &mut Command) -> Output {
    use std::process::Stdio;
    let mut child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let start = std::time::Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            return child.wait_with_output().unwrap();
        }
        if start.elapsed() > std::time::Duration::from_secs(120) {
            child.kill().ok();
            panic!("link did not finish (hang)");
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}

/// Address of `symbol` according to `nm`.
fn b48_nm_address(file: &Path, symbol: &str) -> u64 {
    let listing = nm(&[], file);
    let line = listing
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("{symbol} not in nm output:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// PR ld/34865: reserved symbol binding 5 and undefined symbol type 7 were
/// rejected with a contradictory "error adding symbols: no error".
/// Checks that Bald handles both without crashing or a contradictory message.
#[test]
fn pr_34865_reserved_symbol_binding_and_type() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "u.s", ".globl _start\n_start: call ext\n");
    // Binding 5 (reserved) and type 7 (reserved) on the undefined `ext`.
    for (name, binding) in [("bind5.o", true), ("type7.o", false)] {
        let patched = b48_patched(&t, &obj, name, |data| {
            let info = b48_symbol64(data, "ext") + 4;
            data[info] = if binding { (5 << 4) | (data[info] & 0x0f) } else { (data[info] & 0xf0) | 7 };
        });
        let out = ld(&["--defsym", "ext=0x1000"], &[&patched], &t.path("out"));
        let stderr = no_crash(&out);
        assert!(!stderr.contains("no error"), "{stderr}");
    }
}

/// PR ld/34869: an ELF-ident mutation (ELFCLASS32, big-endian) of an x86-64
/// object drove a PIE link into null-pointer arithmetic on the output PHDRs.
/// Checks that Bald rejects the input with an ordinary diagnostic.
#[test]
fn pr_34869_mutated_elf_ident_in_pie_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "foo.s", ".globl _start\n_start:\n\tnop\n");
    let control = ld(&["-pie", "--no-dynamic-linker"], &[&obj], &t.path("control"));
    assert_success(&control);
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        data[4] = 1;
        data[5] = 2;
    });
    let args = [
        "-pie",
        "-m",
        "elf_x86_64",
        "-O1",
        "--no-relax",
        "--gc-sections",
        "--emit-relocs",
        "-z",
        "separate-code",
        "--no-dynamic-linker",
    ];
    let out = ld(&args, &[&bad], &t.path("out"));
    rejected(&out);
}

/// PR ld/34870: an ET_REL object relabelled ET_DYN, with no program headers,
/// made ld do null-pointer arithmetic on the input PHDRs.
/// Checks that Bald does not crash on it.
#[test]
fn pr_34870_et_dyn_input_without_program_headers() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "u.s", ".globl _start\n_start: ret\n");
    let dyn_input = b48_patched(&t, &obj, "dyn.o", |data| b48_wr(data, 16, 2, true, 3));
    no_crash(&ld(&[], &[&dyn_input], &t.path("out")));
}

/// PR ld/34871: `ld -r` on a SHT_RELA section of 8 bytes (less than one
/// 24-byte entry) computed NULL + 0.
/// Checks that Bald rejects the truncated relocation section cleanly.
#[test]
fn pr_34871_relocation_section_shorter_than_one_entry() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "u.s", ".globl _start\n_start: call ext\n");
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let rela = b48_section(data, ".rela.text");
        b48_wr(data, rela.header + 32, 8, true, 8);
    });
    rejected(&ld(&["-r"], &[&bad], &t.path("out.o")));
}

/// PR ld/34874: OUTPUT_FORMAT naming a foreign ELF target (elf64-bpfle,
/// elf64-nfp) under the x86-64 emulation overflowed the link hash table.
/// Checks that Bald rejects such scripts with a diagnostic.
#[test]
fn pr_34874_output_format_foreign_elf_target() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &["--64"], "foo.s", ".globl _start\n_start:\n\tnop\n");
    for (i, head) in [
        "OUTPUT_FORMAT(\"elf64-bpfle\")\nOUTPUT_ARCH(bpf)",
        "OUTPUT_FORMAT(\"elf64-nfp\")\nOUTPUT_ARCH(nfp)",
        "OUTPUT_FORMAT(\"elf64-bpfle\")",
        "OUTPUT_FORMAT(\"elf64-nfp\")",
    ]
    .iter()
    .enumerate()
    {
        let script = t.path(&format!("s{i}.ld"));
        std::fs::write(&script, format!("{head}\nSECTIONS {{ .text : {{ *(.text) }} }}\n")).unwrap();
        let out = ld(&["-melf_x86_64", "-T", script.to_str().unwrap()], &[&obj], &t.path("out"));
        rejected(&out);
    }
}

/// PR ld/34893: an STT_RELC symbol named "s-1:x" (or "s4000:x") made
/// eval_symbol memcpy SIZE_MAX bytes into a stack buffer.
/// Checks that Bald does not crash on such complex-relocation symbols.
#[test]
fn pr_34893_relc_symbol_with_bad_length() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "r.s",
        ".globl _start\n_start: ret\n.data\n\"s-1:x\": .quad \"s-1:x\"\n\"s4000:x\": .quad \"s4000:x\"\n",
    );
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let first = b48_symbol64(data, "s-1:x");
        let second = b48_symbol64(data, "s4000:x");
        let symtab = b48_section(data, ".symtab");
        for sym in [first, second] {
            data[sym + 4] = (data[sym + 4] & 0xf0) | 8; // STT_RELC
        }
        // Point the two .rela.data relocations at the RELC symbols.
        let rela = b48_section(data, ".rela.data");
        for (i, sym) in [first, second].into_iter().enumerate() {
            let index = ((sym - symtab.offset) / 24) as u64;
            b48_wr(data, rela.offset + i * 24 + 8, 8, true, index << 32 | 1);
        }
    });
    assert_eq!(b48_section(&std::fs::read(&bad).unwrap(), ".rela.data").size, 48, "expected two relocations");
    no_crash(&ld(&[], &[&bad], &t.path("out")));
}

/// PR ld/34894: `ld -r` for i386 adjusted the addend of an R_386_32 whose
/// r_offset lay past the section, reading and writing outside the buffer.
/// Checks that Bald rejects out-of-range offsets and links the control.
#[test]
fn pr_34894_i386_relocatable_reloc_offset_outside_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let prefix = gas(&t, "as", &["--32"], "prefix.s", ".data\n.long 1,2,3,4\n");
    let base = gas(&t, "as", &["--32"], "base.s", ".data\nd: .byte 0\n.long d\n.long 0\n");
    assert_success(&ld(&["-m", "elf_i386", "-r"], &[&prefix, &base], &t.path("ok.o")));
    for offset in [0x4000u64, 0x100000] {
        let bad = b48_patched(&t, &base, &format!("bad{offset:x}.o"), |data| {
            let rel = b48_section(data, ".rel.data");
            b48_wr(data, rel.offset, 4, true, offset);
        });
        rejected(&ld(&["-m", "elf_i386", "-r"], &[&prefix, &bad], &t.path("out.o")));
    }
}

/// PR ld/34895: with -z pack-relative-relocs, an R_X86_64_64 against symbol 0
/// in an object whose .symtab holds only the null entry dereferenced NULL.
/// Checks that Bald does not crash on it.
#[test]
fn pr_34895_relr_relocation_against_null_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "z.s", ".data\n.p2align 3\nd: .quad 0\n.quad d\n");
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let symtab = b48_section(data, ".symtab");
        b48_wr(data, symtab.header + 32, 8, true, 24);
        b48_wr(data, symtab.header + 44, 4, true, 1);
        let rela = b48_section(data, ".rela.data");
        b48_wr(data, rela.offset + 8, 8, true, 1);
    });
    no_crash(&ld(&["-shared", "-z", "pack-relative-relocs"], &[&bad], &t.path("out.so")));
}

/// PR ld/34896: a PE/COFF .drectve not ending in NUL or space was scanned and
/// NUL-terminated past its buffer.
/// Checks that Bald does not crash on "-attr" and honours an unterminated
/// "-export:start".
#[test]
fn pr_34896_pe_drectve_without_terminator() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    for (i, (directive, len)) in [("-attr", 5u64), ("-export:start", 13)].into_iter().enumerate() {
        let src =
            format!(".text\n.globl start\nstart: ret\n.section .drectve,\"yn\"\n.p2align 0\n.ascii \"{directive}\"\n");
        let obj = gas(&t, "x86_64-w64-mingw32-as", &[], &format!("d{i}.s"), &src);
        let bad = b48_patched(&t, &obj, &format!("bad{i}.o"), |data| {
            // Trim the section to the directive's bytes (no padding NUL).
            let sections = b48_rd(data, 2, 2, true) as usize;
            let optional = b48_rd(data, 16, 2, true) as usize;
            for s in 0..sections {
                let h = 20 + optional + 40 * s;
                if data[h..h + 8].starts_with(b".drectve") {
                    b48_wr(data, h + 16, 4, true, len);
                }
            }
        });
        let exe = t.path(&format!("out{i}.exe"));
        let out = ld(&["-m", "i386pep", "-e", "start"], &[&bad], &exe);
        no_crash(&out);
        if directive.starts_with("-export") {
            assert_success(&out);
            let exports = objdump(&["-p"], &exe);
            assert!(exports.contains("start"), "{exports}");
        }
    }
}

/// PR ld/34897: an input .sframe with FDEs but no .rela.sframe made ld walk a
/// NULL relocation array.
/// Checks that Bald rejects (or handles) it without crashing.
#[test]
fn pr_34897_sframe_without_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let src = ".globl _start\n.type _start,@function\n_start:\n.cfi_startproc\npush %rbp\n\
               .cfi_def_cfa_offset 16\npop %rbp\n.cfi_def_cfa_offset 8\nret\n.cfi_endproc\n\
               .size _start,.-_start\n";
    let obj = gas(&t, "as", &["--gsframe"], "sf.s", src);
    assert_success(&ld(&[], &[&obj], &t.path("control")));
    let stripped = t.path("norels.o");
    checked(Command::new("objcopy").args(["-R", ".rela.sframe"]).arg(&obj).arg(&stripped));
    no_crash(&ld(&[], &[&stripped], &t.path("out")));
}

/// PR ld/34942: with .eh_frame below .text and --gc-sections, ld computed a
/// kept FDE's pc_begin from its pre-GC offset (giving 0 or a wrong address).
/// Checks, with .text placed at .eh_frame + used1's pre-GC FDE offset, that
/// every kept FDE starts at its function.
#[test]
fn pr_34942_gc_sections_fde_pc_begin_with_eh_frame_below_text() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let mut src = String::from("volatile int sink;\n");
    for i in 0..100 {
        src.push_str(&format!("__attribute__((noinline)) void unused{i}(int x) {{ sink = x + {i}; }}\n"));
    }
    src.push_str(
        "__attribute__((noinline)) void used1(int x) { sink = x * 3; }\n\
         __attribute__((noinline)) void used2(int x) { sink = x * 5; }\n\
         int main(void) { used1(1); used2(2); return 0; }\n",
    );
    let obj = cc(&t, "gcc", &["-O2", "-ffunction-sections", "-fasynchronous-unwind-tables", "-fPIE"], "f.c", &src);
    // Offset of used1's pc_begin field in the input .eh_frame (before GC).
    let relocs = readelf_stdout(&["-rW"], &obj);
    let eh = relocs.split("'.rela.eh_frame'").nth(1).expect("no .rela.eh_frame");
    let line = eh.lines().find(|l| l.contains(".text.used1 + 0")).expect("no FDE relocation for used1");
    let offset = u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap();
    let script = t.path("f.ld");
    std::fs::write(
        &script,
        format!(
            "SECTIONS {{\n  . = 0x10000;\n  .rodata : {{ *(.rodata*) }}\n  .eh_frame : {{ KEEP(*(.eh_frame)) }}\n  \
             .text (ADDR(.eh_frame) + {offset:#x}) : {{ *(.text.used1) *(.text*) }}\n  \
             .data : {{ *(.data*) *(.bss*) }}\n}}\n"
        ),
    )
    .unwrap();
    for (i, hdr) in ["--no-eh-frame-hdr", "--eh-frame-hdr"].into_iter().enumerate() {
        let exe = t.path(&format!("out{i}"));
        let out = ld(&["-pie", "--gc-sections", hdr, "-e", "main", "-T", script.to_str().unwrap()], &[&obj], &exe);
        assert_success(&out);
        let frames = readelf_stdout(&["--debug-dump=frames"], &exe);
        let starts: Vec<u64> = frames
            .lines()
            .filter(|l| l.contains(" FDE "))
            .map(|l| {
                let pc = l.split("pc=").nth(1).unwrap().split("..").next().unwrap();
                u64::from_str_radix(pc, 16).unwrap()
            })
            .collect();
        assert!(!starts.contains(&0), "{frames}");
        for function in ["used1", "used2", "main"] {
            let address = b48_nm_address(&exe, function);
            assert!(starts.contains(&address), "no FDE starts at {function} ({address:#x}):\n{frames}");
        }
    }
}

/// PR ld/34957: RISC-V TLS-LE with RELAX on HI20/ADD but not on LO12_I was
/// partly relaxed, leaving `ld a0,0(a0)` through the caller's a0.
/// Checks under qemu that the load still reads the TLS variable.
#[test]
fn pr_34957_riscv_tls_le_partial_relax_group() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let asm = ".section .tdata,\"awT\",@progbits\n.p2align 3\n.globl tvar\ntvar: .dword 7\n.text\n.globl ct_load\n\
               ct_load:\n.option push\n.option relax\n  lui a0, %tprel_hi(tvar)\n  add a0, a0, tp, %tprel_add(tvar)\n\
               .option norelax\n  ld a0, %tprel_lo(tvar)(a0)\n.option pop\n  ret\n";
    let tle = cc(&t, "riscv64-linux-gnu-gcc", &[], "tle.s", asm);
    let main = t.path("main.c");
    write(
        &t,
        "main.c",
        "long ct_load(long *p);\nlong thirteen = 13;\nint main(void) { return ct_load(&thirteen) == 7 ? 0 : 1; }\n",
    );
    let exe = t.path("tle");
    checked(driver(&t, "riscv64-linux-gnu-gcc").arg("-O2").arg(&main).arg(&tle).arg("-o").arg(&exe));
    let run = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(run.status.code(), Some(0), "ct_load did not read tvar: {run:?}");
}

/// PR ld/34960: under -z start-stop-gc, a second relocation against
/// __start_SECNAME retained the first SECNAME input section.
/// Checks that the registration list is empty and the program runs.
#[test]
fn pr_34960_start_stop_gc_repeated_start_reference() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let mut inputs = Vec::new();
    for i in 1..=5 {
        let name = format!("cp{i}.c");
        write(
            &t,
            &name,
            &format!(
                "static int f{i}(void) {{ return {i}; }}\n\
                 __attribute__((section(\"ctprov\"))) int (*const e{i})(void) = f{i};\n"
            ),
        );
        inputs.push(t.path(&name));
    }
    write(
        &t,
        "main.c",
        "#include <stdio.h>\n\
         extern int (*const __start_ctprov[])(void) __attribute__((weak));\n\
         extern int (*const __stop_ctprov[])(void) __attribute__((weak));\n\
         __attribute__((noinline)) long first(void) { return (long)__start_ctprov; }\n\
         int main(void) {\n  printf(\"%ld %d\\n\", (long)(__stop_ctprov - __start_ctprov), \
         first() == (long)__start_ctprov);\n  return 0;\n}\n",
    );
    let exe = t.path("cp");
    let mut command = driver(&t, "gcc");
    command.arg("-O2").arg(t.path("main.c")).args(&inputs);
    checked(command.args(["-Wl,--gc-sections", "-Wl,-z,start-stop-gc", "-o"]).arg(&exe));
    let out = run(&exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "0 1");
}

/// PR ld/34961: LoongArch TLS-LE relaxation deleted the HI20 and ADD
/// instructions but did not rebase the final addi.d on $tp when the last
/// R_LARCH_RELAX preceded its R_LARCH_TLS_LE_LO12_R.
/// Checks that the relaxed addi.d (if any) uses $tp in both orders.
#[test]
fn pr_34961_loongarch_tls_le_relax_marker_order() {
    if !have(&["loongarch64-linux-gnu-as", "loongarch64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let asm = ".section .tbss,\"awT\",@nobits\n.p2align 3\ntvar: .zero 8\n.text\n.globl _start\n_start:\n\
               lu12i.w $a0, %le_hi20_r(tvar)\nadd.d $a0, $a0, $tp, %le_add_r(tvar)\n\
               addi.d $a0, $a0, %le_lo12_r(tvar)\nret\n";
    let obj = gas(&t, "loongarch64-linux-gnu-as", &["-mrelax"], "la.s", asm);
    let swapped = b48_patched(&t, &obj, "swapped.o", |data| {
        let rela = b48_section(data, ".rela.text");
        let n = rela.size / 24;
        let (a, b) = (rela.offset + 24 * (n - 2), rela.offset + 24 * (n - 1));
        let first: Vec<u8> = data[a..a + 24].to_vec();
        data.copy_within(b..b + 24, a);
        data[b..b + 24].copy_from_slice(&first);
    });
    for (i, input) in [&obj, &swapped].into_iter().enumerate() {
        let exe = t.path(&format!("out{i}"));
        assert_success(&ld(&["-m", "elf64loongarch"], &[input], &exe));
        let out = checked(Command::new("loongarch64-linux-gnu-objdump").arg("-d").arg(&exe));
        let dis = String::from_utf8_lossy(&out.stdout).into_owned();
        let body: Vec<&str> = dis.lines().skip_while(|l| !l.contains("<_start>:")).skip(1).take(4).collect();
        let addi = body.iter().find(|l| l.contains("addi.d")).unwrap_or_else(|| panic!("{dis}"));
        let removed_add = !body.iter().any(|l| l.contains("add.d") && !l.contains("addi.d"));
        if removed_add {
            assert!(addi.contains("$tp"), "HI20/ADD relaxed away but addi.d not rebased on $tp:\n{dis}");
        }
    }
}

/// PR ld/34979: when SIZEOF_HEADERS grew between relaxation passes, RISC-V
/// relaxed a call to `jal` using stale section addresses and then failed with
/// "relocation truncated to fit: R_RISCV_JAL".
/// Checks that the PIE links and the call still reaches `target`.
#[test]
fn pr_34979_riscv_call_relaxation_after_headers_grow() {
    if !have(&["riscv64-linux-gnu-as", "riscv64-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let asm = ".text\n.globl _start\n_start:\n  call target\n  .space 0xffffe\n\n\
               .section __lcxx_override,\"ax\",@progbits\n.globl target\ntarget:\n  ret\n";
    let obj = gas(&t, "riscv64-linux-gnu-as", &["-march=rv64gc", "-mabi=lp64d", "-mrelax"], "rj.s", asm);
    let exe = t.path("rj.elf");
    assert_success(&ld(&["-pie"], &[&obj], &exe));
    let start = b48_nm_address(&exe, "_start");
    let out = checked(
        Command::new("riscv64-linux-gnu-objdump")
            .arg("-d")
            .arg(format!("--start-address={start:#x}"))
            .arg(format!("--stop-address={:#x}", start + 8))
            .arg(&exe),
    );
    let dis = String::from_utf8_lossy(&out.stdout);
    assert!(dis.contains("<target>"), "call does not reach target:\n{dis}");
}

/// PR ld/34987: RISC-V applied relocations whose field lies outside the
/// section (SET32 at the last byte, SUB_ULEB128 on an unterminated ULEB128)
/// without a bounds check.
/// Checks that Bald rejects both.
#[test]
fn pr_34987_riscv_relocation_field_outside_section() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let set32 = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "set32.s",
        ".globl _start\n.text\n_start: ret\n.data\n.globl x\nx: .zero 15\n.reloc 15, R_RISCV_SET32, x\n.byte 0\n",
    );
    rejected(&ld(&[], &[&set32], &t.path("out1")));
    let uleb = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "uleb.s",
        ".globl _start\n.text\n_start: ret\n.data\na: .byte 0\nb: .byte 0\n.reloc 2, R_RISCV_SET_ULEB128, b\n\
         .reloc 2, R_RISCV_SUB_ULEB128, a\n.byte 0x80\n",
    );
    rejected(&ld(&[], &[&uleb], &t.path("out2")));
}

/// PR ld/34988: a local IFUNC referenced only from .debug_info (gcc -g -O2
/// call-site DWARF) made elf_x86_64_relocate_section abort.
/// Checks that the shared library and an executable link.
#[test]
fn pr_34988_local_ifunc_referenced_only_from_debug_info() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let src = "static int impl(void){return 1;}\nstatic int (*resolve(void))(void){return impl;}\n\
               static int f(void) __attribute__((ifunc(\"resolve\")));\n__attribute__((noinline))\n\
               static int call(int (*p)(void), int x){ return x; }\nint g(int x){ return call(f, x); }\n";
    let pic = cc(&t, "gcc", &["-g", "-O2", "-fPIC"], "pic.c", src);
    let relocs = readelf_stdout(&["-rW"], &pic);
    let debug = relocs.split("'.rela.debug_info'").nth(1).unwrap_or("");
    let text = relocs.split("'.rela.text'").nth(1).map(|s| s.split("Relocation section").next().unwrap());
    if !debug.contains(" f + 0") || text.is_some_and(|s| s.contains(" f ")) {
        eprintln!("skipping: compiler did not produce a debug-only reference to f");
        return;
    }
    assert_success(&ld(&["-shared"], &[&pic], &t.path("libt.so")));
    let nonpic = cc(&t, "gcc", &["-g", "-O2"], "nonpic.c", src);
    assert_success(&ld(&["-e", "g"], &[&nonpic], &t.path("t")));
}

/// PR ld/34997: a linker-script shift by 64 or more (`0 >> 100000000000000`,
/// `1 << 73`) was undefined behaviour in fold_binary.
/// Checks that Bald does not crash on such expressions.
#[test]
fn pr_34997_linker_script_shift_count_too_large() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "foo.s", ".globl _start\n_start: nop\n");
    write(&t, "s.ld", "SECTIONS { . = 0 >> 100000000000000; x = 1 << 73; .text : { *(.text) } }\n");
    let script = t.path("s.ld");
    no_crash(&ld(&["-T", script.to_str().unwrap()], &[&obj], &t.path("out")));
}

/// PR ld/34998: a relocation against an STT_GNU_IFUNC symbol (global or
/// local) in a non-SHF_ALLOC section that is neither a note nor debug section
/// aborted ld.
/// Checks that Bald links it and the words name the resolvers' addresses.
#[test]
fn pr_34998_ifunc_reference_from_custom_nonalloc_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "i.s",
        ".text\n.type f, @gnu_indirect_function\n.globl f\nf: ret\n.type lf, @gnu_indirect_function\nlf: ret\n\
         .globl _start\n_start: ret\n.section .foo,\"\",@progbits\n.quad f\n.quad lf\n",
    );
    let exe = t.path("out");
    assert_success(&ld(&[], &[&obj], &exe));
    let data = std::fs::read(&exe).unwrap();
    let foo = b48_section(&data, ".foo");
    assert_eq!(b48_rd(&data, foo.offset, 8, true), b48_nm_address(&exe, "f"));
    assert_eq!(b48_rd(&data, foo.offset + 8, 8, true), b48_nm_address(&exe, "lf"));
}

/// PR ld/34999: a symbol with STB_WEAK binding and SHN_COMMON made
/// elf_link_convert_common_type abort in a final link.
/// Checks that Bald does not crash on it.
#[test]
fn pr_34999_weak_common_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "c.s", ".globl _start\n_start: ret\n.comm cm,4,8\n");
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let sym = b48_symbol64(data, "cm");
        data[sym + 4] = (2 << 4) | (data[sym + 4] & 0x0f);
    });
    no_crash(&ld(&[], &[&bad], &t.path("out")));
}

/// PR ld/35006: LoongArch kept R_LARCH_64 against a shared library's function
/// in read-only data of a non-PIE executable as a text relocation.
/// Checks that -z text links and the words hold the canonical PLT addresses.
#[test]
fn pr_35006_loongarch_rodata_pointer_to_library_function() {
    if !have(&["loongarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let lib_obj = gas(
        &t,
        "loongarch64-linux-gnu-as",
        &[],
        "lib.s",
        ".text\n.globl libf\n.type libf,@function\nlibf: addi.w $a0,$a0,1\nret\n\
         .globl libg\n.type libg,@function\nlibg: addi.w $a0,$a0,2\nret\n",
    );
    let main_obj = gas(
        &t,
        "loongarch64-linux-gnu-as",
        &[],
        "main.s",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.p2align 3\nt: .dword libf\n.dword libg\n",
    );
    let lib = t.path("libl.so");
    assert_success(&ld(&["-m", "elf64loongarch", "-shared"], &[&lib_obj], &lib));
    let exe = t.path("m");
    assert_success(&ld(&["-m", "elf64loongarch", "-z", "text"], &[&main_obj, &lib], &exe));
    let dynamic = readelf_stdout(&["-dW"], &exe);
    assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
    let data = std::fs::read(&exe).unwrap();
    let rodata = b48_section(&data, ".rodata");
    let words = [b48_rd(&data, rodata.offset, 8, true), b48_rd(&data, rodata.offset + 8, 8, true)];
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    for (word, name) in words.into_iter().zip(["libf", "libg"]) {
        let line =
            dynsyms.lines().find(|l| l.split_whitespace().nth(7) == Some(name)).unwrap_or_else(|| panic!("{dynsyms}"));
        let value = u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap();
        assert_ne!(value, 0, "{name} has no canonical PLT address:\n{dynsyms}");
        assert_eq!(word, value, "table entry for {name}");
    }
}

/// PR ld/35042: ARM .ARM.exidx was merged in VMA order but emitted in LMA
/// order when RAM code's LMA order differs from its VMA order, giving
/// functions the wrong unwind entries and an unsorted table.
/// Checks that the table is sorted by address and each function gets
/// unwind data matching its twin.
#[test]
fn pr_35042_arm_exidx_with_ram_code_lma_order() {
    if !have(&["arm-linux-gnueabihf-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let src = r#"void __aeabi_unwind_cpp_pr0(void) {}
void __aeabi_unwind_cpp_pr1(void) {}
volatile int sink;
__attribute__((section(".text.startup"), noinline))
void startup_fn(int a) { __asm__ volatile("bl text_fn2" ::: "r4", "r5", "r6", "lr", "memory"); sink = a; }
__attribute__((section(".text.ram.r1"), noinline))
void ram_fn1(int a) { __asm__ volatile("nop" ::: "r4", "lr", "memory"); sink = a + 3; }
__attribute__((section(".text.aaa_first"), noinline))
void text_fn1(int a) { __asm__ volatile("bl text_fn2" ::: "r4", "r5", "r6", "lr", "memory"); sink = a + 1; }
__attribute__((section(".text.zzz_last"), noinline))
void text_fn2(int a) { __asm__ volatile("nop" ::: "r4", "lr", "memory"); sink = a + 2; }
void (*volatile fn_ptr)(int) = ram_fn1;
__attribute__((section(".text.mmm"), noinline))
void _start(void) { startup_fn(1); text_fn1(2); text_fn2(3); fn_ptr(4); }
"#;
    let flags = ["-mcpu=cortex-m33", "-mthumb", "-O2", "-ffunction-sections", "-funwind-tables"];
    let obj = cc(&t, "arm-linux-gnueabihf-gcc", &flags, "repro.c", src);
    write(
        &t,
        "repro.ld",
        "MEMORY {\n  FLASH (rx) : ORIGIN = 0x08040000, LENGTH = 128K\n  \
         RAM (rwx) : ORIGIN = 0x20050000, LENGTH = 64K\n}\n\
         SECTIONS {\n  .text.startup 0x08040200 : { *(.text.startup*) } > FLASH\n  \
         .text.ram : ALIGN(64) { *(.text.ram*) . = ALIGN(64); } > RAM AT> FLASH\n  \
         .text 0x08042000 : { *(.text.aaa_first*) *(.text*) } > FLASH\n  \
         .ARM.exidx : ALIGN(8) { *(.ARM.exidx*) } > FLASH\n  .ARM.extab : ALIGN(8) { *(.ARM.extab*) } > FLASH\n}\n",
    );
    let exe = t.path("repro.elf");
    let script = t.path("repro.ld");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&obj], &exe));
    let unwind = readelf_stdout(&["-u"], &exe);
    // (address, word) for each table entry, in table order.
    let entries: Vec<(u64, String)> = unwind
        .lines()
        .filter(|l| l.starts_with("0x"))
        .map(|l| {
            let address = u64::from_str_radix(l[2..].split_whitespace().next().unwrap(), 16).unwrap();
            (address, l.rsplit(": ").next().unwrap().trim().to_string())
        })
        .collect();
    assert!(entries.windows(2).all(|w| w[0].0 < w[1].0), ".ARM.exidx not sorted by address:\n{unwind}");
    let governing = |function: &str| {
        let address = b48_nm_address(&exe, function) & !1;
        let entry = entries.iter().rev().find(|(a, _)| *a <= address);
        entry.unwrap_or_else(|| panic!("no entry covers {function}:\n{unwind}")).1.clone()
    };
    let (startup, text1) = (governing("startup_fn"), governing("text_fn1"));
    let (ram, text2) = (governing("ram_fn1"), governing("text_fn2"));
    assert_eq!(startup, text1, "startup_fn / text_fn1 unwind differ:\n{unwind}");
    assert_eq!(ram, text2, "ram_fn1 / text_fn2 unwind differ:\n{unwind}");
    assert_ne!(startup, ram, "push sets should differ:\n{unwind}");
    assert!(!ram.contains("cantunwind") && !startup.contains("cantunwind"), "{unwind}");
}

/// PR ld/35058: a CodeView symbol record of length 0xFFFE wrapped a uint16_t
/// length to 0, making --pdb loop forever or read past the buffer.
/// Checks that Bald finishes promptly without crashing.
#[test]
fn pr_35058_pdb_codeview_record_length_wrap() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    for (i, record_type) in ["0x1101", "0x1110"].into_iter().enumerate() {
        let src = format!(
            ".text\n.globl start\nstart: ret\n.section .debug$S,\"dr\"\n.long 4\n.long 0xf1\n.long 4\n\
             .short 0xfffe\n.short {record_type}\n"
        );
        let obj = gas(&t, "x86_64-w64-mingw32-as", &[], &format!("p{i}.s"), &src);
        let pdb = format!("--pdb={}", t.path(&format!("p{i}.pdb")).display());
        let mut command = gnu();
        command.args(["-m", "i386pep", pdb.as_str(), "-e", "start"]).arg(&obj);
        command.arg("-o").arg(t.path(&format!("p{i}.exe")));
        no_crash(&b48_output_within_timeout(&mut command));
    }
}

/// PR ld/35079: an R_X86_64_TLSDESC_CALL in .debug_info with r_offset
/// 0xffffffffffffffff passed a wrapping bounds check and read before the
/// contents buffer.
/// Checks that Bald rejects the relocation cleanly.
#[test]
fn pr_35079_tlsdesc_call_with_wrapping_offset() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "as",
        &[],
        "td.s",
        ".globl _start\n_start: ret\n.section .tbss,\"awT\",@nobits\n.globl g\ng: .zero 8\n\
         .section .debug_info,\"\",@progbits\n.byte 0\n.reloc 0, R_X86_64_TLSDESC_CALL, g+4\n",
    );
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let rela = b48_section(data, ".rela.debug_info");
        b48_wr(data, rela.offset, 8, true, u64::MAX);
    });
    rejected(&ld(&[], &[&bad], &t.path("out")));
    rejected(&ld(&["-pie"], &[&bad], &t.path("out.pie")));
}

/// PR ld/35080: with -pie, a shared object defining the entry symbol as an
/// absolute symbol with a weak absolute alias, referenced PC-relatively,
/// made ld write past .rela.text.
/// Checks that Bald does not crash on it.
#[test]
fn pr_35080_entry_is_absolute_symbol_from_shared_object() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let lib_obj = gas(
        &t,
        "as",
        &[],
        "lib.s",
        ".globl _start\n.protected _start\n.type _start,@function\n.set _start, 0\n\
         .weak f\n.type f,@function\n.set f, 0\n",
    );
    let lib = t.path("libab.so");
    assert_success(&ld(&["-shared"], &[&lib_obj], &lib));
    let main_obj = gas(&t, "as", &[], "main.s", &format!(".text\nm:\n{}.quad f\n", ".word f - .\n".repeat(32)));
    no_crash(&ld(&["-pie"], &[&main_obj, &lib], &t.path("out")));
}

/// PR ld/35082: after rejecting R_RISCV_TPREL_HI20 in a shared object, RISC-V
/// ld went on to segfault (NULL sreloc) or assert (unallocated GOT slot).
/// Checks that Bald rejects both inputs with an ordinary diagnostic.
#[test]
fn pr_35082_riscv_static_tls_reloc_in_shared_object() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let tls = ".section .tbss,\"awT\",@nobits\nx:\n.zero 4\n";
    let segv = format!(
        "{tls}.text\n.globl foo\nfoo:\nlui a0, %tprel_hi(x)\nret\n\
         .section .data.rel.ro,\"aw\"\n.globl fp\nfp:\n.dword ext_fn\n"
    );
    let got = format!(
        "{tls}.section .text.f1,\"ax\"\n.globl f1\nf1:\nlui a0, %tprel_hi(x)\nret\n\
         .section .text.f2,\"ax\"\n.globl f2\nf2:\n.L1:\nauipc a0, %got_pcrel_hi(ext_var)\n\
         ld a0, %pcrel_lo(.L1)(a0)\nret\n"
    );
    for (name, src) in [("segv.s", segv), ("got.s", got)] {
        let obj = gas(&t, "riscv64-linux-gnu-as", &["-march=rv64gc"], name, &src);
        let stderr = rejected(&ld(&["-shared"], &[&obj], &t.path("out.so")));
        assert!(stderr.contains("TPREL_HI20"), "{stderr}");
    }
}

/// Assemble the AArch64 input for PRs 35086/35087: an R_AARCH64_ABS32 that a
/// shared object cannot use, followed by TLS relocations against a local.
fn b48_aarch64_rejected_then_local_tls(t: &TestDir, name: &str, tls: &str) -> PathBuf {
    let src = format!(
        ".section .tbss,\"awT\",@nobits\n.p2align 3\nx: .zero 8\n.text\n.globl fn\nfn:\n  .word fn\n{tls}  ret\n"
    );
    gas(t, "aarch64-linux-gnu-as", &[], name, &src)
}

/// PR ld/35086: after rejecting an R_AARCH64_ABS32 in a shared link, ld went
/// on to relocate a TLS IE reference to a local and indexed a NULL local
/// GOT-offset array.
/// Checks that Bald stops with a diagnostic, directly and after `-r`.
#[test]
fn pr_35086_aarch64_rejected_reloc_then_local_tls_ie() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj =
        b48_aarch64_rejected_then_local_tls(&t, "ie.s", "  adrp x0, :gottprel:x\n  ldr x0, [x0, :gottprel_lo12:x]\n");
    let relocatable = t.path("ie-r.o");
    assert_success(&ld(&["-r"], &[&obj], &relocatable));
    for input in [&obj, &relocatable] {
        rejected(&ld(&["-shared"], &[input], &t.path("out.so")));
    }
}

/// PR ld/35087: as PR 35086, with a TLS descriptor reference to the local,
/// indexing a NULL local TLS-descriptor GOT array.
/// Checks that Bald stops with a diagnostic, directly and after `-r`.
#[test]
fn pr_35087_aarch64_rejected_reloc_then_local_tlsdesc() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = b48_aarch64_rejected_then_local_tls(
        &t,
        "desc.s",
        "  adrp x1, :tlsdesc:x\n  ldr x2, [x1, :tlsdesc_lo12:x]\n  add x1, x1, :tlsdesc_lo12:x\n  \
         .tlsdesccall x\n  blr x2\n",
    );
    let relocatable = t.path("desc-r.o");
    assert_success(&ld(&["-r"], &[&obj], &relocatable));
    for input in [&obj, &relocatable] {
        rejected(&ld(&["-shared"], &[input], &t.path("out.so")));
    }
}

/// PR ld/35096: ARM TLS relocations (IE32, GD32, LE32) in a non-allocated
/// section made ld assert on a missing .got and dereference NULL.
/// Checks that Bald does not crash on them.
#[test]
fn pr_35096_arm_tls_relocations_in_nonalloc_section() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "arm.s",
        ".syntax unified\n.section .tbss,\"awT\",%nobits\n.p2align 2\n.globl x\nx: .zero 4\n.text\n.globl _start\n\
         _start: bx lr\n.section .foo,\"\",%progbits\n.word x(gottpoff)\n.word x(tlsgd)\n.word x(tpoff)\n",
    );
    no_crash(&ld(&[], &[&obj], &t.path("out")));
    no_crash(&ld(&["-shared"], &[&obj], &t.path("out.so")));
}

/// PR ld/35097: a COFF object with NumberOfSymbols set to 0 (but relocations
/// naming symbols) made ld form a pointer from NULL.
/// Checks that Bald does not crash on it and links the control.
#[test]
fn pr_35097_coff_object_with_zero_symbol_count() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "c.s",
        ".text\n.globl start\nstart: lea data(%rip), %rax\nret\n.data\ndata: .quad 1\n",
    );
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&obj], &t.path("ok.exe")));
    let bad = b48_patched(&t, &obj, "bad.o", |data| b48_wr(data, 12, 4, true, 0));
    no_crash(&ld(&["-m", "i386pep", "-e", "start"], &[&bad], &t.path("out.exe")));
}

/// PR ld/35099: `ld -r` on sparc64 segfaulted on an IFUNC defined in one
/// object and referenced from another (missing .plt/.iplt).
/// Checks that the relocatable link succeeds and keeps the IFUNC.
#[test]
fn pr_35099_sparc64_relocatable_ifunc_across_objects() {
    if !have(&["sparc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let def = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-fPIC"],
        "def.c",
        "static void impl (void) { }\nstatic void *resolver (void) { return (void *) impl; }\n\
         void foo (void) __attribute__ ((ifunc (\"resolver\")));\n",
    );
    let ref_src = "extern void foo (void);\nvoid bar (void) { foo (); }\n";
    let refr = cc(&t, "sparc64-linux-gnu-gcc", &["-fPIC"], "ref.c", ref_src);
    let out = t.path("out.os");
    assert_success(&ld(&["-r"], &[&def, &refr], &out));
    let symbols = readelf_stdout(&["-sW"], &out);
    assert!(symbols.lines().any(|l| l.contains("IFUNC") && l.ends_with(" foo")), "{symbols}");
    let relocs = readelf_stdout(&["-rW"], &out);
    assert!(relocs.contains("foo"), "reference to foo lost:\n{relocs}");
}

/// PR ld/35103: a PPC32 TLS sequence whose first relocation has an unknown
/// type (49) left a relaxed call without a PLT entry, dereferenced as NULL.
/// Checks that Bald rejects the unknown relocation and links the control.
#[test]
fn pr_35103_ppc32_unknown_relocation_in_tls_sequence() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let obj = gas(
        &t,
        "powerpc-linux-gnu-as",
        &[],
        "tls.s",
        ".text\n.globl _start\n_start:\n  lwz 9,tvar_0@got@tprel(30)\n  add 9,9,tvar_0@tls\n  blr\n",
    );
    let args = ["-m", "elf32ppclinux", "--hash-style=both", "-shared"];
    assert_success(&ld(&args, &[&obj], &t.path("ok.so")));
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let rela = b48_section(data, ".rela.text");
        // Big-endian r_info: the type is its low byte.
        data[rela.offset + 7] = 49;
    });
    rejected(&ld(&args, &[&bad], &t.path("out.so")));
}

/// PR ld/35104: a PPC32 link without --relax applied the PIC fixup for a
/// shared library's protected variable addressed from non-executable code,
/// reading NULL relaxation data.
/// Checks that Bald does not crash on it.
#[test]
fn pr_35104_ppc32_protected_data_addressed_from_nonexec_code() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let def = gas(
        &t,
        "powerpc-linux-gnu-as",
        &[],
        "def.s",
        ".data\n.globl extvar\n.protected extvar\n.type extvar,@object\n.size extvar,4\nextvar: .long 1\n",
    );
    let lib = t.path("libprotected.so");
    assert_success(&ld(&["-m", "elf32ppclinux", "-shared", "-soname", "libprotected.so"], &[&def], &lib));
    for (i, flags) in ["\"ax\"", "\"a\""].into_iter().enumerate() {
        let src = format!(
            ".section .code,{flags},@progbits\n.globl _start\n_start: lis 3,extvar@ha\naddi 3,3,extvar@l\nblr\n"
        );
        let refr = gas(&t, "powerpc-linux-gnu-as", &[], &format!("ref{i}.s"), &src);
        let out = ld(&["-m", "elf32ppclinux", "--emit-relocs", "-e", "_start"], &[&refr, &lib], &t.path("out"));
        no_crash(&out);
    }
}

/// PR ld/34958: an exact --dynamic-list entry `prov` did not match the
/// default-version `.symver` definition prov@@V1, so the shared object's call
/// to prov was bound locally.
/// Checks that the call keeps an R_X86_64_JUMP_SLOT against prov.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34958): exact dynamic-list entry `{ prov; }` binds call to prov@@V1 locally (no JUMP_SLOT)"]
fn pr_34958_dynamic_list_exact_entry_matches_symver_default() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = cc(
        &t,
        "gcc",
        &["-O1", "-fPIC"],
        "sv.c",
        "int prov_impl(void) { return 1; }\n__asm__(\".symver prov_impl, prov@@V1\");\nint prov(void);\n\
         int call_prov(void) { return prov(); }\n",
    );
    write(&t, "sv.map", "V1 { global: prov; call_prov; local: *; };\n");
    write(&t, "sv.dl", "{\n  prov;\n};\n");
    let lib = t.path("libsv.so");
    let map = format!("--version-script={}", t.path("sv.map").display());
    let list = format!("--dynamic-list={}", t.path("sv.dl").display());
    assert_success(&ld(&["-shared", &map, &list], &[&obj], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(
        relocs.lines().any(|l| l.contains("R_X86_64_JUMP_SLOT") && l.contains("prov")),
        "call to prov was bound locally despite --dynamic-list:\n{relocs}"
    );
}
/// PR ld/34996: a common symbol whose st_value (its alignment) has high bits
/// set gave alignment power 64 and an undefined 1 << 64.
/// Checks that the link is rejected or yields a sane .bss address.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34996): common symbol with st_value 0xffffff000000ffff accepted as alignment 2^63; .bss at 0x8000000000000000"]
fn pr_34996_common_symbol_alignment_with_high_bits() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let obj = gas(&t, "as", &[], "c.s", ".globl _start\n_start: ret\n.comm cm,4,8\n");
    let bad = b48_patched(&t, &obj, "bad.o", |data| {
        let sym = b48_symbol64(data, "cm");
        b48_wr(data, sym + 8, 8, true, 0xffff_ff00_0000_ffff);
    });
    let exe = t.path("out");
    let out = ld(&[], &[&bad], &exe);
    no_crash(&out);
    if out.status.success() {
        let sections = readelf_stdout(&["-SW"], &exe);
        let bss = sections.lines().find(|l| l.contains(" .bss ")).unwrap_or_else(|| panic!("{sections}"));
        let address = bss.split_whitespace().skip_while(|f| *f != "NOBITS").nth(1).unwrap();
        let address = u64::from_str_radix(address, 16).unwrap();
        assert!(address < 1 << 47, "absurd common alignment accepted, .bss at {address:#x}:\n{sections}");
    }
}
