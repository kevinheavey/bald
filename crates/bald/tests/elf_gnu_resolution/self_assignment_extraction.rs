#![cfg(target_os = "linux")]
//! GNU ld extracts no archive member for a name a script or `--defsym`
//! assigns, except for an assignment that reads the name it assigns (`fc =
//! fc + 0`, `--defsym=fc=fc`): that read is of the definition it replaces.
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_drivers::write_fixture;

#[test]
fn an_assignment_reading_its_own_name_extracts_the_member_that_defines_it() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile(
        "start.s",
        ".text\n.globl _start\n_start:\n  call g\n  mov %eax, %edi\n  mov $60, %eax\n  syscall\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let member = t.obj(
        "fc.s",
        ".text\n.globl fc\n.type fc,@function\nfc:\n  mov $7, %eax\n  ret\n.section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    t.archive("libfc.a", &[&member], "rcs");
    let script = write_fixture(t.path("self.ld"), "fc = fc + 0;\ng = fc;\n");
    let script = script.to_str().unwrap();
    for args in [
        &["--defsym=fc=fc", "--defsym=g=fc"][..],
        &["--defsym=g=fc", "--defsym=fc=fc"],
        &["--defsym=fc=fc+0", "--defsym=g=fc"],
        &[script],
    ] {
        let mut link = vec!["-flavor", "ld.bfd", "-static"];
        link.extend_from_slice(args);
        let exe = t.link_ok(&link);
        assert_eq!(run(&exe).status.code(), Some(7), "{args:?}");
    }
}
