#![cfg(target_os = "linux")]
use crate::support::{link, linked, tool};
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::{available, read_at_va};
use bald_test_support_drivers::{ScratchDir, command_in, llvm_mc_file, scratch_dir};
use std::path::{Path, PathBuf};

fn setup() -> Option<ScratchDir> {
    (available("llvm-mc") && available("llvm-readelf") && available("llvm-objdump")).then(scratch_dir)
}

/// Assemble rv64gc code without linker-relaxation markers.
fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, "riscv64-linux-gnu", &["-mattr=+c,-relax"], name, source)
}

/// A section's `(address, size)` from `readelf -S`.
fn section(image: &Path, name: &str) -> (u64, u64) {
    let text = tool("llvm-readelf", &["-S", "-W"], image);
    let line = text
        .lines()
        .find(|line| line.split_whitespace().any(|field| field == name))
        .unwrap_or_else(|| panic!("no {name} in {text}"));
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    (u64::from_str_radix(fields[2], 16).unwrap(), u64::from_str_radix(fields[4], 16).unwrap())
}

/// GNU ld rewrites an `auipc` (`R_RISCV_PCREL_HI20`) whose target is beyond its
/// ±2 GiB reach but within a `lui`'s into `lui` in a position-dependent rv64
/// image (`riscv_zero_pcrel_hi_reloc`). LLD 23 has no such rewrite: it reports
/// "relocation R_RISCV_PCREL_HI20 out of range: -1048575 is not in [-524288,
/// 524287]".
#[test]
fn a34_riscv_01_lld_mode_does_not_rewrite_an_out_of_reach_auipc_to_lui() {
    let Some(ref dir) = setup() else { return };
    assemble(dir, "a", ".text\n.globl _start\n_start:\n1: auipc a0, %pcrel_hi(t)\n addi a0, a0, %pcrel_lo(1b)\n");
    let args = ["a.o", "-Ttext=0x100000000", "--defsym", "t=0x1234", "-o"];
    // GNU mode keeps GNU ld's rewrite.
    linked(dir, "ld", &[&args[..], &["gnu"]].concat());
    let text = tool("llvm-objdump", &["-d", "--no-show-raw-insn"], &dir.join("gnu"));
    assert!(text.contains("lui\ta0, 0x1"), "{text}");
    let out = link(dir, "ld.lld", &[&args[..], &["lld"]].concat());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("out of range"), "LLD 23 refuses the auipc: {stderr}");
}

/// GNU mode `-shared`: an `auipc`/`addi` (`R_RISCV_PCREL_HI20`) naming a
/// default-visibility absolute symbol (`.set abs1, 0x100100` and `.globl abs1`
/// in another object) links, writing `abs1 - P`, which is wrong once the
/// library is loaded anywhere but 0.
#[test]
fn a34_riscv_02_gnu_shared_pcrel_to_a_preemptible_absolute_symbol_is_refused() {
    let Some(ref dir) = setup() else { return };
    // In another object, so the assembler cannot fold the absolute value.
    assemble(dir, "a", ".text\n.globl f\nf:\n1: auipc a0, %pcrel_hi(abs1)\n addi a0, a0, %pcrel_lo(1b)\n ret\n");
    assemble(dir, "b", ".globl abs1\n.set abs1, 0x100100\n");
    let out = link(dir, "ld", &["-shared", "a.o", "b.o", "-o", "a.so"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("abs1"), "GNU ld 2.44 refuses the link: {stderr}");
}

/// GNU mode `-pie`/`-shared`: a lone `%lo` (`R_RISCV_LO12_I` `addi a0, a0,
/// %lo(loc)`, `R_RISCV_LO12_S` `sw a0, %lo(gd)(a1)`) naming a local or global
/// data symbol is refused ("cannot be used in a position-independent output").
/// GNU ld 2.44 (and 2.42) only refuse the `%hi` half (`R_RISCV_HI20`); they
/// link these, writing the link-time low 12 bits (which a page-aligned load
/// bias leaves unchanged), with no dynamic relocation. (LLD 23 refuses, as
/// ld.lld mode does.)
#[test]
fn a34_riscv_03_gnu_pic_lone_lo12_links_with_link_time_low_bits() {
    let Some(ref dir) = setup() else { return };
    assemble(
        dir,
        "a",
        ".text\n.globl _start\n_start:\n addi a0, a0, %lo(loc)\n sw a0, %lo(gd)(a1)\n ret\n\
         .data\n.zero 0x10\nloc: .quad 0\n.globl gd\ngd: .quad 0\n",
    );
    for mode in ["-pie", "-shared"] {
        let out = link(dir, "ld", &[mode, "a.o", "-o", "out"]);
        assert!(out.status.success(), "{mode}: GNU ld 2.44 links a lone %lo: {}", String::from_utf8_lossy(&out.stderr));
        let relocs = tool("llvm-readelf", &["-r", "-W"], &dir.join("out"));
        assert!(!relocs.contains("R_RISCV_LO12"), "{mode}: {relocs}");
    }
}

/// GNU mode: an `R_RISCV_PCREL_LO12_I` whose symbol is a section symbol with a
/// non-zero addend (`.reloc ., R_RISCV_PCREL_LO12_I, .text+4`) is resolved by
/// looking up the HI20 at the section symbol's own value and adding the addend
/// to the value, silently pairing it with an unrelated `auipc` at the section
/// start. GNU ld 2.44 refuses it ("dangerous relocation: %pcrel_lo section
/// symbol with an addend").
#[test]
fn a34_riscv_04_gnu_pcrel_lo12_against_a_section_symbol_with_an_addend_is_refused() {
    let Some(ref dir) = setup() else { return };
    assemble(
        dir,
        "a",
        ".option norvc\n.text\n.globl _start\n_start:\n auipc a0, %pcrel_hi(var)\n auipc a1, %pcrel_hi(var+32)\n\
         .reloc ., R_RISCV_PCREL_LO12_I, .text+4\n addi a0, a0, 0\n.data\nvar: .zero 64\n",
    );
    let syms = tool("llvm-readelf", &["-r", "-W"], &dir.join("a.o"));
    assert!(syms.contains(".text + 4"), "the LO12 names the section symbol: {syms}");
    let out = link(dir, "ld", &["a.o", "-o", "out"]);
    assert!(
        !out.status.success(),
        "GNU ld 2.44 refuses a %pcrel_lo section symbol with an addend: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn feature_note(value: u32) -> String {
    format!(
        ".section .note.gnu.property,\"a\",@note\n.p2align 3\n.word 4, 16, 5\n.asciz \"GNU\"\n\
         .word 0xc0000000, 4, {value}, 0\n"
    )
}

/// The instruction words `source` assembles to.
fn words(dir: &Path, name: &str, source: &str) -> Vec<u32> {
    code(&assemble(dir, name, &format!(".option norvc\n{source}")), ".text")
}

/// The words of a section, from `readelf -x`'s file bytes.
fn code(image: &Path, name: &str) -> Vec<u32> {
    let file = image.with_extension("bin");
    let dump = format!("--dump-section={name}={}", file.display());
    let out = std::process::Command::new("llvm-objcopy").arg(dump).arg(image).arg("/dev/null").output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    std::fs::read(file).unwrap().as_chunks().0.iter().map(|&word| u32::from_le_bytes(word)).collect()
}

/// An image that promises Zicfilp's landing pads has the psABI's landing pad
/// PLT, as LLD 23 and GNU ld write, and IFUNC stubs that open with a pad: the
/// default ones fault where the pads are enforced. An image without the
/// promise keeps the default PLT.
#[test]
fn landing_pad_property_selects_the_landing_pad_plt() {
    let Some(ref dir) = setup() else { return };
    if !available("llvm-objcopy") {
        eprintln!("skipping: llvm-objcopy is not available");
        return;
    }
    assemble(dir, "lib", ".globl g, h\n.type g,@function\n.type h,@function\ng: ret\nh: ret\n");
    let low = |word: u32| i64::from(word as i32 >> 20);
    let high = |word: u32| i64::from((word & 0xffff_f000) as i32);
    for ld in ["ld", "ld.lld"] {
        linked(dir, ld, &["-shared", "lib.o", "-o", "lib.so"]);
        for (bits, pads) in [(1, true), (3, true), (4, true), (2, false)] {
            let source = format!("{}.text\n.globl _start\n_start: call g@plt\n call h@plt\n", feature_note(bits));
            assemble(dir, "a", &source);
            linked(dir, ld, &["-shared", "a.o", "lib.so", "-o", "out"]);
            let image = dir.join("out");
            let plt = code(&image, ".plt");
            let (address, _) = section(&image, ".plt");
            let (slots, _) = section(&image, ".got.plt");
            let (upper, load) =
                ((slots.wrapping_sub(address) as i64 + 0x800) >> 12, slots.wrapping_sub(address) & 0xfff);
            let low12 = ((load as i64) << 52) >> 52;
            let header = if pads {
                format!(
                    "auipc t3, {upper}\nsub t1, t1, t2\nld t2, {low12}(t3)\naddi t1, t1, -48\n\
                     addi t0, t3, {low12}\nsrli t1, t1, 1\nld t0, 8(t0)\njr t2\n"
                )
            } else {
                format!(
                    "auipc t2, {upper}\nsub t1, t1, t3\nld t3, {low12}(t2)\naddi t1, t1, -44\n\
                     addi t0, t2, {low12}\nsrli t1, t1, 1\nld t0, 8(t0)\njr t3\n"
                )
            };
            assert_eq!(plt[..8], words(dir, "header", &header), "{ld} {bits}: PLT0");
            let shape = if pads {
                "auipc zero, 0\nauipc t2, 0\nld t2, 0(t2)\njalr t1, t2\n"
            } else {
                "auipc t3, 0\nld t3, 0(t3)\njalr t1, t3\nnop\n"
            };
            let shape = words(dir, "entry", shape);
            assert_eq!(plt.len(), 16);
            for (i, entry) in plt[8..].as_chunks::<4>().0.iter().enumerate() {
                let at = usize::from(pads);
                let mut masked = *entry;
                masked[at] &= 0xfff;
                masked[at + 1] &= 0xf_ffff;
                assert_eq!(masked[..], shape, "{ld} {bits}: entry {i}");
                let pc = address + 32 + 16 * i as u64 + 4 * at as u64;
                let slot = pc.wrapping_add_signed(high(entry[at]) + low(entry[at + 1]));
                assert_eq!(slot, slots + 16 + 8 * i as u64, "{ld} {bits}: entry {i}'s slot");
            }
            // The static image's IFUNC stub.
            let source = format!(
                "{}.text\n.globl _start, f\n.type f,@gnu_indirect_function\nf: ret\n_start: call f\n",
                feature_note(bits)
            );
            assemble(dir, "s", &source);
            linked(dir, ld, &["-static", "s.o", "-o", "static"]);
            let image = dir.join("static");
            let sections = tool("llvm-readelf", &["-S", "-W"], &image);
            let name = if sections.contains(" .iplt ") { ".iplt" } else { ".plt" };
            let stub = code(&image, name);
            let stub = &stub[stub.len() - 4..];
            assert_eq!(stub[0] == 0x17, pads, "{ld} {bits}: {stub:x?}");
            assert_eq!(stub[3], shape[3], "{ld} {bits}: {stub:x?}");
        }
    }
}

/// The landing pad PLT binds lazily through its own PLT0 arithmetic: glibc
/// finds each function by the offset PLT0 derives from the entry's return
/// address. (A CPU without Zicfilp runs `lpad` as a no-op.)
#[test]
fn landing_pad_plt_binds_lazily() {
    let Some(ref dir) = setup() else { return };
    let libc = "/usr/riscv64-linux-gnu/lib/libc.so.6";
    let Some(qemu) = ["qemu-riscv64-static", "qemu-riscv64"].into_iter().find(|qemu| available(qemu)) else {
        eprintln!("skipping: needs qemu-riscv64-static and qemu-riscv64");
        return;
    };
    if !Path::new(libc).exists() || !available("llvm-objcopy") {
        eprintln!("skipping: llvm-objcopy is not available");
        return;
    }
    // Third in the PLT, `strlen` gives the length `write` and `_exit` use.
    let source = format!(
        "{}.text\n.globl _start\n_start:\n call getpid@plt\n call getuid@plt\n lla a0, text\n call strlen@plt\n\
         mv s0, a0\n mv a2, a0\n li a0, 1\n lla a1, text\n call write@plt\n mv a0, s0\n call _exit@plt\n\
         .section .rodata\ntext: .asciz \"bound\"\n",
        feature_note(1)
    );
    llvm_mc_file(dir, "riscv64-linux-gnu", &["-mattr=+c,+d,-relax", "-target-abi=lp64d"], "a", &source);
    for ld in ["ld", "ld.lld"] {
        let interpreter = "/lib/ld-linux-riscv64-lp64d.so.1";
        linked(dir, ld, &["-pie", "-z", "lazy", "-dynamic-linker", interpreter, "a.o", libc, "-o", "out"]);
        assert_eq!(code(&dir.join("out"), ".plt")[8], 0x17, "{ld}: not the landing pad PLT");
        let out = std::process::Command::new(qemu)
            .args(["-L", "/usr/riscv64-linux-gnu"])
            .arg(dir.join("out"))
            .env_remove("LD_BIND_NOW")
            .output()
            .unwrap();
        assert_eq!((out.status.code(), &out.stdout[..]), (Some(5), &b"bound"[..]), "{ld}: {out:?}");
    }
}

/// `-z zicfiss=always` (LLD 23 sets `GNU_PROPERTY_RISCV_FEATURE_1_CFI_SS` in
/// the merged `GNU_PROPERTY_RISCV_FEATURE_1_AND`, 1 -> 3) and `-z
/// zicfiss-report=error` / `-z zicfilp-unlabeled-report=error` (LLD 23 fails:
/// "file does not have GNU_PROPERTY_RISCV_FEATURE_1_CFI_SS property").
#[test]
fn a34_riscv_05_lld_mode_riscv_cfi_options_act_like_lld() {
    let Some(ref dir) = setup() else { return };
    assemble(dir, "a", &format!("{}.text\n.globl _start\n_start: ret\n", feature_note(1)));
    assemble(dir, "b", &format!("{}.text\n.globl g\ng: ret\n", feature_note(1)));
    linked(dir, "ld.lld", &["-z", "zicfiss=always", "a.o", "b.o", "-o", "forced"]);
    // FEATURE_1_AND's type, size and value words, as `readelf -x` prints them.
    let notes = tool("llvm-readelf", &["-x", ".note.gnu.property"], &dir.join("forced"));
    assert!(notes.contains("000000c0 04000000 03000000"), "LLD 23 adds CFI_SS: {notes}");
    for report in ["zicfiss-report=error", "zicfilp-unlabeled-report=error"] {
        let lacking = if report.starts_with("zicfiss") { "a.o" } else { "c.o" };
        if lacking == "c.o" {
            assemble(dir, "c", &format!("{}.text\n.globl h\nh: ret\n", feature_note(2)));
        }
        let out = link(dir, "ld.lld", &["-z", report, lacking, "b.o", "-o", "reported"]);
        assert!(
            !out.status.success(),
            "-z {report}: LLD 23 refuses an input lacking the property: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// GNU mode built-in layout without `-z separate-code` (the RISC-V and AArch64
/// default; `-z noseparate-code` on x86): GNU ld's `DATA_SEGMENT_END` re-runs
/// `DATA_SEGMENT_ALIGN` without the page-offset skew when that saves a common
/// page (`lang_size_segment`: `first = -base & (page-1)`, `last = end &
/// (page-1)`, both non-zero, base and end on different pages, `first + last <=
/// page`). For a riscv64 static link of a 2-byte `.text`, 0x2000 bytes of
/// `.data` and 0xf60 of `.bss`, GNU ld 2.44 (and 2.42) put `.data` at 0x11000;
/// bald keeps 0x110b2, which also moves `__DATA_BEGIN__`, `__global_pointer$`
/// and `_end`.
#[test]
fn a34_riscv_06_gnu_data_segment_saves_a_page_like_lang_size_segment() {
    let Some(ref dir) = setup() else { return };
    assemble(dir, "a", ".text\n.globl _start\n_start: ret\n.data\n.zero 0x2000\n.bss\n.zero 0xf60\n");
    linked(dir, "ld", &["a.o", "-o", "out"]);
    let image = dir.join("out");
    let (text, text_size) = section(&image, ".text");
    let (data, _) = section(&image, ".data");
    assert_eq!((text, text_size), (0x100b0, 2), "the inputs GNU ld 2.44 lays out");
    assert_eq!(data, 0x11000, "GNU ld 2.44 drops the skew to save a page");
}

/// A `.quad` in `.rodata` naming a shared library's data object or function is
/// refused ("relocation R_RISCV_64 cannot be used against symbol `dv' in
/// read-only section"). LLD 23 links it as in a non-PIE: the object gets a copy
/// relocation (`R_RISCV_COPY`) and the function a canonical PLT entry, so no
/// dynamic relocation touches the read-only word. (The same refusal happens on
/// x86-64 and AArch64; LLD 23 links all three.) Offending code: the ld.lld-mode
/// read-only word path, which does not offer the import an address in a PIE.
#[test]
fn a34_riscv_07_lld_pie_readonly_word_to_a_library_symbol_uses_copy_and_canonical_plt() {
    let Some(ref dir) = setup() else { return };
    assemble(
        dir,
        "lib",
        ".text\n.globl f1\n.type f1,@function\nf1: ret\n.data\n.globl dv\n.type dv,@object\n.size dv,8\ndv: .quad 1\n",
    );
    assemble(dir, "main", ".text\n.globl _start\n_start: ret\n.section .rodata\n.quad dv\n.quad f1\n");
    linked(dir, "ld.lld", &["-shared", "lib.o", "-o", "lib.so"]);
    let out = link(dir, "ld.lld", &["-pie", "main.o", "lib.so", "-o", "out"]);
    assert!(out.status.success(), "LLD 23 links it: {}", String::from_utf8_lossy(&out.stderr));
    let relocs = tool("llvm-readelf", &["-r", "-W"], &dir.join("out"));
    assert!(relocs.contains("R_RISCV_COPY") && relocs.contains("R_RISCV_JUMP_SLOT"), "{relocs}");
    assert!(!relocs.contains("R_RISCV_64 "), "{relocs}");
}

/// Every `auipc rd` followed by a load from `rd`: (auipc address, load
/// target). Read instruction bytes directly: objdump releases print either
/// individual bytes or a single little-endian instruction word.
fn auipc_load_targets(image: &Path) -> Vec<(u64, u64)> {
    let (address, size) = section(image, ".text");
    let bytes = read_at_va(image, address, size as usize);
    let mut insns = Vec::new();
    let mut at = 0;
    while at + 2 <= bytes.len() {
        if bytes[at] & 3 != 3 {
            at += 2;
            continue;
        }
        assert!(at + 4 <= bytes.len(), "truncated instruction at {at:#x}");
        let word = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        insns.push((address + at as u64, word));
        at += 4;
    }
    let mut targets = Vec::new();
    for (i, &(address, word)) in insns.iter().enumerate() {
        if word & 0x7f != 0x17 {
            continue;
        }
        let rd = (word >> 7) & 0x1f;
        if let Some(&(_, load)) =
            insns[i + 1..].iter().find(|(_, insn)| insn & 0x7f == 0x03 && (insn >> 15) & 0x1f == rd)
        {
            let high = i64::from((word & 0xffff_f000) as i32);
            let low = i64::from((load as i32) >> 20);
            targets.push((address, address.wrapping_add_signed(high + low)));
        }
    }
    targets
}

/// The `r_offset` of the dynamic relocation of type `rtype` naming `symbol`.
fn dynamic_slot(image: &Path, rtype: &str, symbol: &str) -> u64 {
    let relocs = tool("llvm-readelf", &["-r", "-W"], image);
    let line = relocs
        .lines()
        .find(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            fields.get(2) == Some(&rtype) && fields.get(4) == Some(&symbol)
        })
        .unwrap_or_else(|| panic!("no {rtype} against {symbol}: {relocs}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The addend of an `R_RISCV_TLSDESC_HI20` (`%tlsdesc_hi(lv+8)`) names an
/// offset into the thread-local, never into its GOT entry. GNU ld 2.44
/// `-shared` drops it (GNU ld PR 34262) and LLD 23 adds it to the slot's
/// address; Bald refuses a library's descriptor with an addend, which has
/// no room for it, in both personalities. An executable relaxing
/// `%tlsdesc_hi(ext+4)` of an imported thread-local to initial-exec loads
/// from a slot whose `R_RISCV_TLS_TPREL64` carries the +4.
#[test]
fn a34_riscv_08_tlsdesc_hi20_addends_follow_each_personality() {
    let Some(ref dir) = setup() else { return };
    assemble(dir, "ext", ".section .tbss,\"awT\",@nobits\n.globl ext\next: .zero 16\n");
    assemble(
        dir,
        "main",
        ".text\n.globl _start\n_start:\n\
         .La: auipc a0, %tlsdesc_hi(lv+8)\n ld a1, %tlsdesc_load_lo(.La)(a0)\n\
         addi a0, a0, %tlsdesc_add_lo(.La)\n jalr t0, 0(a1), %tlsdesc_call(.La)\n\
         .Lc: auipc a0, %tlsdesc_hi(ext+4)\n ld a1, %tlsdesc_load_lo(.Lc)(a0)\n\
         addi a0, a0, %tlsdesc_add_lo(.Lc)\n jalr t0, 0(a1), %tlsdesc_call(.Lc)\n\
         .section .tbss,\"awT\",@nobits\n.globl lv\nlv: .zero 16\n",
    );
    for name in ["gnu", "lld"] {
        let linker = bald_as(dir, &format!("ld.{}", if name == "gnu" { "bfd" } else { "lld" }));
        let out = command_in(&linker, dir).args(["-shared", "main.o", "-o", "lib.so"]).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.code() == Some(1) && stderr.contains("non-zero addend"), "{name}: {stderr}");
        let mut previous = None;
        let library = format!("{name}-ext.so");
        let output = format!("{name}-out");
        for cache in [PathBuf::from("0"), dir.join(format!("{name}-cache"))] {
            for _ in 0..2 {
                let run = |args: &[&str]| {
                    let out = command_in(&linker, dir).env("BALD_CACHE", &cache).args(args).output().unwrap();
                    assert!(out.status.success(), "{name} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
                };
                run(&["-shared", "ext.o", "-o", &library]);
                run(&["main.o", &library, "-o", &output]);
                let image = dir.join(&output);
                let loads = auipc_load_targets(&image);
                let slot = dynamic_slot(&image, "R_RISCV_TLS_TPREL64", "ext");
                assert_eq!(loads.len(), 1, "{name}: one initial-exec load: {loads:x?}");
                assert_eq!(loads[0].1, slot, "{name}: the initial-exec slot itself");
                let relocs = tool("llvm-readelf", &["-r", "-W"], &image);
                assert!(
                    relocs.lines().any(|line| line.contains("R_RISCV_TLS_TPREL64") && line.contains("ext + 4")),
                    "{name}: the slot's offset carries the addend: {relocs}"
                );
                let (text_address, text_size) = section(&image, ".text");
                let current = (slot, loads, read_at_va(&image, text_address, text_size as usize));
                if let Some(previous) = &previous {
                    assert_eq!(&current, previous, "{name}: cold and cached instructions, targets and slot bytes");
                }
                previous = Some(current);
            }
        }
    }
}
