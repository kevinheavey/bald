#![cfg(target_os = "linux")]
//! The accepted ranges of i386 `R_386_8`/`R_386_16` and x86-64
//! `R_X86_64_SIZE32` fields under each personality, beside GNU ld 2.44 and
//! LLD.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

/// Link `args` into `out` with each personality's reference and bald,
/// requiring success for GNU ld's personality when `gnu`, for LLD's when
/// `lld`, then `check` each linked `.data`.
fn each_linker(t: &AsmLinks, args: &[&str], gnu: bool, lld: bool, check: impl Fn(&[u8])) {
    let [[gnu_ld, bald], [lld_ld, bald_lld]] = t.pairs();
    for (linker, expected) in [(gnu_ld, gnu), (bald, gnu), (lld_ld, lld), (bald_lld, lld)] {
        let result = t.link(&linker, args);
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.success(), expected, "{} {args:?}:\n{stderr}", linker.display());
        if expected {
            let image = Image::read(&t.path("out"));
            check(image.contents(image.expect(".data")));
        }
    }
}

/// GNU ld accepts an `R_386_8`/`R_386_16` value down to -2^width, wrapping
/// it as an unsigned field would; LLD rejects values below the signed range.
#[test]
fn i386_narrow_fields_accept_gnu_unsigned_wraps() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let object = t.obj_for("narrow", "i386-linux-gnu", &[], ".globl _start\n_start: ret\n.data\n.byte X8\n.word X16\n");
    for (value, symbol) in [(-256i64, "X8"), (-129, "X8"), (-65536, "X16"), (-32769, "X16")] {
        let (offset, width) = if symbol == "X8" { (0, 1) } else { (1, 2) };
        let defsym = format!("{symbol}={value}");
        let args = ["-m", "elf_i386", "--defsym", "X8=0", "--defsym", "X16=0", "--defsym", &defsym, &object];
        let expected = (value.rem_euclid(1 << (width * 8)) as u32).to_le_bytes();
        each_linker(&t, &args, true, false, |data| assert_eq!(data[offset..offset + width], expected[..width]));
    }
}

/// GNU ld accepts a `R_X86_64_SIZE32` size above 2^31 that fits 32 unsigned
/// bits and rejects a negative size plus addend; LLD does the opposite.
#[test]
fn size32_ranges_follow_each_personality() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    for (name, size, addend, gnu, lld) in
        [("large", 0x9000_0000i64, 0i64, true, false), ("negative", 4, -20, false, true)]
    {
        let object = t.obj(
            name,
            &format!(".globl _start\n_start: ret\n.data\n.long item@SIZE{addend:+}\n.globl item\nitem: .long 0\n.size item,{size}\n"),
        );
        let expected = ((size + addend) as u32).to_le_bytes();
        each_linker(&t, &[&object], gnu, lld, |data| assert_eq!(data[..4], expected, "{name}"));
    }
}

/// Nothing extends an x86 `R_*_PC8`/`PC16`, a RISC-V conditional branch, an
/// s390x `je` or, in LLD's mode, a PPC32 `beq` to another section. The room
/// an incremental link leaves after each `.text` section put the targets out
/// of reach, and links failed that both linkers and a plain link accept.
#[test]
fn incremental_slots_keep_every_short_branch_in_reach() {
    let Some(t) = AsmLinks::ready(&["clang"], false) else { return };
    let cases = [
        ("x86_64", ".byte 0xeb\n.reloc ., R_X86_64_PC8, last-1\n.byte 0", 5),
        ("x86_64", ".byte 0x66, 0xe9\n.reloc ., R_X86_64_PC16, last-2\n.short 0", 1400),
        ("i386", ".byte 0xeb\n.reloc ., R_386_PC8, last\n.byte -1", 5),
        ("riscv64", ".option norelax\n.reloc ., R_RISCV_BRANCH, last\n.word 0x00050063", 176),
        ("s390x", "je last", 2800),
        ("powerpc", "beq last", 1400),
    ];
    for (index, (arch, branch, filler)) in cases.into_iter().enumerate() {
        let fillers: String = (0..20).map(|i| format!(".section .text.f{i},\"ax\"\n.zero {filler}\n")).collect();
        let object = t.obj_for(
            &format!("short{index}"),
            &format!("{arch}-linux-gnu"),
            &[],
            &format!(
                ".globl _start, last\n.hidden last\n.text\n_start: {branch}\n{fillers}\
                 .section .text.last,\"ax\"\nlast: .zero 8\n"
            ),
        );
        // GNU ld needs to be told of i386.
        let emulation: &[&str] = if arch == "i386" { &["-m", "elf_i386"] } else { &[] };
        for personality in ["ld.bfd", "ld.lld"] {
            for incremental in ["--no-incremental", "--incremental"] {
                let args = [emulation, &[incremental, "--emit-relocs", &object]].concat();
                t.link_ok(&t.bald(personality), &args);
            }
        }
    }
}
