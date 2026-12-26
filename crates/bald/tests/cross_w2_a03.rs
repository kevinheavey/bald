use bald_test_support_base::elf_tools::{bald_ok, clang_object, read_at_va, sym_addr};
use bald_test_support_elf::aarch64::A;

/// A byte-aligned input can start with data immediately before aligned code.
/// Scanning from the data at 0xffb must not skip the ADRP at 0xffc.
#[test]
fn erratum_843419_after_a_data_byte() {
    let Some(t) = A::with_tools() else { return };
    for offset in [0xff4, 0xff8, 0xffc, 0x1000] {
        let src = format!(
            r#"
            .text
            .balign 4096
            .space {}
            .section .text.odd,"ax"
            .byte 0
            .globl _start
_start:
            adrp x1, value
            ldr x2, [sp]
            ldr x0, [x1, :lo12:value]
            mov x8, #93
            svc #0
            .data
            .space 24
value:      .quad 42
"#,
            offset - 1
        );
        let obj = clang_object(&t.path("odd.s"), &src, &["-target", "aarch64-linux-gnu"]);
        // Clang 23 aligns executable sections to 4. Set only .text.odd's
        // sh_addralign so the leading byte and mapping symbols stay intact.
        let mut bytes = std::fs::read(&obj).unwrap();
        let elf = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
        let odd = elf.sections().position(|sh| elf.section_name_eq(sh, b".text.odd")).unwrap();
        let align = elf.section_table_offset() + 64 * odd + 48;
        bytes[align..align + 8].copy_from_slice(&1u64.to_le_bytes());
        std::fs::write(&obj, bytes).unwrap();
        for enabled in [false, true] {
            let exe = t.path("out");
            let mut args = vec!["-static", "-Ttext=0x400000", "-Tdata=0x600000", "--fix-cortex-a53-843419"];
            if !enabled {
                args.push("--no-fix-cortex-a53-843419");
            }
            bald_ok(&exe, &args, &[&obj]);
            let word = |va| u32::from_le_bytes(read_at_va(&exe, va, 4).try_into().unwrap());
            let branch = |va: u64| {
                let insn = word(va);
                assert_eq!(insn >> 26, 5, "expected b at {va:#x}");
                va.wrapping_add_signed(((insn << 6) as i32 >> 4) as i64)
            };
            let pc = sym_addr(&exe, "_start");
            assert_eq!(pc, 0x400000 + offset);
            let site = pc + 8;
            let load = 0xf940_0c20; // ldr x0, [x1, #24]
            if enabled && matches!(offset, 0xff8 | 0xffc) {
                let stub = branch(site);
                assert_eq!(word(stub), load);
                assert_eq!(branch(stub + 4), site + 4);
            } else {
                assert_eq!(word(site), load);
            }
        }
    }
}
