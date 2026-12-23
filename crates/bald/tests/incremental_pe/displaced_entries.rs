//! What a patch may leave at, or point back to, an address its object moved
//! from.

use crate::support::CONSOLE;
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, export_rva, pe_data_directory, pe_section, read_at_rva, run, stderr, tools};
use std::process::Command;

const X64: &str = "x86_64-pc-windows-msvc";
/// `mov $42,%eax; ret`
const RETURNS_42: [u8; 6] = [0xb8, 42, 0, 0, 0, 0xc3];

fn link(t: &P, inputs: &[&str], exports: &[&str]) -> String {
    let output = Command::new(bald_executable())
        .args(bald_test_support_incremental::SERIAL_STATS)
        .args(CONSOLE)
        .args(exports)
        .arg(format!("/out:{}", t.path("app.exe").display()))
        .args(inputs.iter().map(|input| t.path(input)))
        .env("BALD_CACHE", t.path("cache"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    stderr(&output)
}

/// A switch table's `.long case - table` holds the case plus the entry's
/// own offset, which can equal the address of a function that moved.
#[test]
fn switch_table_entries_are_not_function_addresses() {
    skip_unless!(tools());
    let t = P::new();
    let unit = |padding: usize| {
        let source = format!(
            ".text\n.globl entry\nentry: ret\n\
             .Lfirst: ret\n\
             .Lsecond: mov $42,%eax; ret; nop; nop\n\
             .globl after\nafter: mov $7,%eax; ret\n.fill {padding},1,0x90\n\
             .section .rdata,\"dr\"\n.globl table\n\
             table: .long .Lfirst-table, .Lsecond-table\n"
        );
        t.cc_flags(X64, "unit.s", &source, &[]);
    };
    let user = t.cc_flags(X64, "user.s", ".text\n.globl user\nuser: call after\nret\n", &[]);
    let user = user.file_name().unwrap().to_str().unwrap();
    let inputs = ["unit.obj", user];
    let exports = ["/export:table,DATA", "/export:user", "/export:after"];
    let check = || {
        let image = t.path("app.exe");
        let table = export_rva(&image, "table");
        let entry = i32::from_le_bytes(read_at_rva(&image, table + 4, 4).try_into().unwrap());
        let case = table.wrapping_add_signed(i64::from(entry));
        assert_eq!(read_at_rva(&image, case, 6), RETURNS_42);
    };
    unit(0);
    link(&t, &inputs, &exports);
    check();
    unit(300);
    let log = link(&t, &inputs, &exports);
    assert!(log.contains("patch-link"), "{log}");
    check();
}
