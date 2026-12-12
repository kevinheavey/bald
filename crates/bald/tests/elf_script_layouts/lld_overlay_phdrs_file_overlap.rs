#![cfg(target_os = "linux")]
//! OVERLAY members placed in one `PHDRS` LOAD share an address, so LLD gave
//! them the same file offset and rejected the layout ("section .ov1 file
//! range overlaps with .ov2"). GNU ld lays them out by load address, one after
//! the other in the file, and so does Bald (LLD #222577).
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::process::Command;

#[test]
fn overlay_members_follow_each_other_in_the_file() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.compile(
        "a.s",
        ".globl _start\n_start: ret\n.section .fast,\"ax\"\n.quad 1\n.section .mydata,\"aw\"\n.quad 2, 3\n\
         .section .note.GNU-stack,\"\",@progbits\n",
        &[],
    );
    let script = write_fixture(
        t.path("s.ld"),
        "PHDRS { hdr PT_LOAD FILEHDR PHDRS; }\nSECTIONS { . = 0x400000 + SIZEOF_HEADERS;\n\
         .text : { *(.text*) } :hdr\nOVERLAY 0x500000 : AT(0x600000) { .ov1 { *(.fast) } .ov2 { *(.mydata) } } }",
    );
    let (image, output) = t.link(&["-flavor", "ld.lld", "-T", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let headers = Command::new("readelf").args(["-SW"]).arg(&image).checked_output();
    let headers = String::from_utf8_lossy(&headers.stdout);
    let field = |name: &str| -> (u64, u64, u64) {
        let line = headers.lines().find(|line| line.contains(&format!(" {name} "))).expect(name);
        let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
        let hex = |index: usize| u64::from_str_radix(fields[index], 16).unwrap();
        (hex(2), hex(3), hex(4))
    };
    let (ov1, ov2) = (field(".ov1"), field(".ov2"));
    assert_eq!((ov1.0, ov2.0), (0x500000, 0x500000), "{headers}");
    assert_eq!(ov2.1, ov1.1 + ov1.2, "{headers}");
    let bytes = std::fs::read(&image).unwrap();
    assert_eq!(bytes[ov1.1 as usize], 1);
    assert_eq!(bytes[ov2.1 as usize], 2);
}
