//! `.eh_frame` descriptions that take other inputs too.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, readelf_stdout, sym_addr};

/// With a data command or a move of `.` in the description, the unwind table
/// became a second `.eh_frame` that overlapped the first, and the link failed.
#[test]
fn eh_frame_holds_other_inputs_beside_data_and_dot_commands() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "a.s",
        ".text\n.globl _start\n_start: .cfi_startproc\nret\n.cfi_endproc\n\
         .section .extra,\"a\"\n.globl extra\nextra: .quad 0x1122334455667788\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = t.path("image");
    for body in [
        "*(.eh_frame) *(.extra) LONG(0)",
        "*(.extra) LONG(0) *(.eh_frame)",
        "LONG(0) *(.eh_frame) *(.extra)",
        "*(.eh_frame) *(.extra) . = ALIGN(64);",
        "*(.eh_frame) . += 8; *(.extra)",
    ] {
        let script = format!("SECTIONS {{ . = 0x401000; .text : {{ *(.text) }} .eh_frame : {{ {body} }} }}");
        let script = t.write("layout.ld", &script);
        for flavor in ["ld.bfd", "ld.lld"] {
            bald_ok(&image, &["-flavor", flavor, "-T", script.to_str().unwrap()], &[&object]);
            let sections = readelf_stdout(&["-SW"], &image);
            let rows: Vec<&str> = sections.lines().filter(|line| line.contains(" .eh_frame ")).collect();
            let [row] = rows[..] else { panic!("{flavor} {body}: {sections}") };
            let fields: Vec<&str> = row.split_once(']').unwrap().1.split_whitespace().collect();
            let number = |field: usize| u64::from_str_radix(fields[field], 16).unwrap();
            let (address, offset, size) = (number(2), number(3), number(4));
            let start = sym_addr(&image, "extra") - address;
            assert!(start + 8 <= size, "{flavor} {body}: {row}");
            let bytes = std::fs::read(&image).unwrap();
            let start = (offset + start) as usize;
            assert_eq!(bytes[start..start + 8], 0x1122_3344_5566_7788u64.to_le_bytes(), "{flavor} {body}");
            if body.starts_with("*(.eh_frame)") {
                assert!(readelf_stdout(&["--debug-dump=frames"], &image).contains(" FDE "), "{flavor} {body}");
            }
        }
    }
}
