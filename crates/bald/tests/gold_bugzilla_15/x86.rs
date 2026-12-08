//! x86 relocation processing, PLT and property-note checks on output bytes.

use super::*;

/// Gold PR 26939: gold relaxed `movl foo@GOTPCREL+4(%rip), %eax` (addend
/// 0, not -4) into `lea foo+4`. GOTPCRELX may only be relaxed when the
/// addend is -4; these loads must stay loads of the GOT entry's next four
/// bytes (the high half of `foo`'s address).
#[test]
fn pr_26939_gotpcrelx_with_other_addend_is_not_relaxed() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        ".globl _start\n_start:\n\tmovl foo@GOTPCREL(%rip), %eax\n\
         \tmovl foo@GOTPCREL+4(%rip), %eax\n\tmovq foo@GOTPCREL+4(%rip), %rax\n\
         .globl foo\nfoo: ret\n",
    );
    f.gold_ok(&["-no-pie", "a.o", "-o", "out"]);
    let start = f.symbol("out", "_start").unwrap();
    let foo = f.symbol("out", "foo").unwrap();
    let (text_addr, _, _) = f.section("out", ".text").unwrap();
    let text = f.section_bytes("out", ".text");
    let (got_addr, _, _) = f.section("out", ".got").unwrap_or_else(|| panic!("{}", f.readelf(&["-S"], "out")));
    let got = f.section_bytes("out", ".got");
    let at = (start - text_addr) as usize;
    // (offset of the ModRM-addressed load from _start, opcode bytes, length)
    for (offset, opcode, len) in [(6usize, &[0x8b, 0x05][..], 6u64), (12, &[0x48, 0x8b, 0x05][..], 7)] {
        let insn = &text[at + offset..at + offset + len as usize];
        assert_eq!(&insn[..opcode.len()], opcode, "instruction at _start+{offset} rewritten: {insn:02x?}");
        let disp = i32::from_le_bytes(insn[len as usize - 4..].try_into().unwrap()) as i64;
        let target = (start + offset as u64 + len).wrapping_add_signed(disp);
        let slot = (target - 4 - got_addr) as usize;
        assert_eq!(u64::from_le_bytes(got[slot..slot + 8].try_into().unwrap()), foo, "load at _start+{offset}");
    }
}

/// Gold PR 26972: with IBT, gold's lazy TLSDESC PLT entry (the target of
/// DT_TLSDESC_PLT) lacked `endbr64`, so the indirect call through a lazy
/// TLS descriptor faulted. If the output has a lazy TLSDESC entry, it must
/// start with `endbr64`; otherwise the descriptor is resolved eagerly.
#[test]
fn pr_26972_ibt_tlsdesc_plt_entry_starts_with_endbr64() {
    let Some(f) = Fixture::native(&["as", "gcc"]) else { return };
    let property = "\t.section .note.gnu.property,\"a\"\n\t.p2align 3\n\t.long 4\n\t.long 16\n\t.long 5\n\
                    \t.string \"GNU\"\n\t.long 0xc0000002\n\t.long 4\n\t.long 3\n\t.p2align 3\n";
    f.asm(
        "t1",
        &format!(
            "\t.text\n\t.globl t1\n\t.type t1,@function\nt1:\n\tendbr64\n\tsubq $8, %rsp\n\
             \tleaq v1@TLSDESC(%rip), %rax\n\tcall *v1@TLSCALL(%rax)\n\taddq %fs:0, %rax\n\
             \taddq $8, %rsp\n\tret\n\t.globl t2\nt2:\n\tendbr64\n\tjmp ext@PLT\n{property}"
        ),
    );
    f.asm("v", &format!("\t.section .tbss,\"awT\",@nobits\n\t.globl v1\nv1: .zero 4\n{property}"));
    f.run_ok("gcc", &["-shared", "-nostdlib", "-fuse-ld=bfd", "v.o", "-o", "libv.so"]);
    f.gold_ok(&["-shared", "-z", "lazy", "t1.o", "libv.so", "-o", "out.so"]);
    assert!(f.readelf(&["-n"], "out.so").contains("IBT"), "IBT property lost");
    let dynamic = f.readelf(&["-d"], "out.so");
    let Some(line) = dynamic.lines().find(|line| line.contains("(TLSDESC_PLT)")) else {
        let relocs = f.readelf(&["-r"], "out.so");
        assert!(relocs.contains("R_X86_64_TLSDESC"), "no TLSDESC relocation:\n{relocs}");
        return;
    };
    let plt = u64::from_str_radix(line.split_whitespace().last().unwrap().trim_start_matches("0x"), 16).unwrap();
    let (section, _, _) = f.section("out.so", ".plt").unwrap();
    let bytes = f.section_bytes("out.so", ".plt");
    let at = (plt - section) as usize;
    assert_eq!(&bytes[at..at + 4], &[0xf3, 0x0f, 0x1e, 0xfa], "TLSDESC PLT entry at {plt:#x}");
}

/// Gold PR 28006: i386 links dropped `.note.gnu.property`, losing the
/// IBT/SHSTK markings. A 32-bit output of marked inputs must keep the note
/// and its PT_GNU_PROPERTY segment.
#[test]
fn pr_28006_i386_keeps_gnu_property_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas(
        "as",
        "s",
        "\t.text\n\t.globl _start\n_start:\n\tendbr32\n\thlt\n\
         \t.section .note.gnu.property,\"a\"\n\t.p2align 2\n\t.long 4\n\t.long 12\n\t.long 5\n\
         \t.string \"GNU\"\n\t.long 0xc0000002\n\t.long 4\n\t.long 3\n",
        &["--32"],
    );
    f.gold_ok(&["-m", "elf_i386", "s.o", "-o", "s"]);
    let notes = f.readelf(&["-n"], "s");
    assert!(notes.contains("x86 feature: IBT, SHSTK"), "{notes}");
    assert!(f.readelf(&["-l"], "s").contains("GNU_PROPERTY"));
}

/// Gold PR 28098: an R_X86_64_NONE entry with symbol 0 in `.rela.eh_frame`
/// made gold give up on the section, leaving an empty `.eh_frame_hdr`
/// lookup table. Both FDEs must be indexed.
#[test]
fn pr_28098_none_reloc_in_eh_frame_keeps_hdr_table() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        "\t.text\n\t.globl _start\n\t.type _start,@function\n_start:\n\t.cfi_startproc\n\tcall f\n\tret\n\
         \t.cfi_endproc\n\t.type f,@function\nf:\n\t.cfi_startproc\n\tret\n\t.cfi_endproc\n\
         \t.section .eh_frame,\"a\",@unwind\n\t.reloc 0x24, R_X86_64_NONE\n",
    );
    assert!(f.readelf(&["-r"], "a.o").contains("R_X86_64_NONE"));
    f.gold_ok(&["--eh-frame-hdr", "a.o", "-o", "out"]);
    let hdr = f.section_bytes("out", ".eh_frame_hdr");
    assert_eq!(hdr[0], 1, "version");
    assert_ne!(hdr[2], 0xff, "fde_count encoding omitted: {hdr:02x?}");
    assert_ne!(hdr[3], 0xff, "table encoding omitted: {hdr:02x?}");
    assert_eq!(u32::from_le_bytes(hdr[8..12].try_into().unwrap()), 2, "fde_count: {hdr:02x?}");
    assert_eq!(hdr.len(), 12 + 2 * 8);
}
