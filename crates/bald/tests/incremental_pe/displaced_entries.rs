//! What a patch may leave at, or point back to, an address its object moved
//! from.

use crate::support::CONSOLE;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, run, stderr, tools};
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
/// own offset, which can equal the address of a function that moved. Assembly
/// may keep the table with code.
#[test]
fn switch_table_entries_are_not_function_addresses() {
    skip_unless!(tools());
    [".rdata,\"dr\"", ".text$table,\"xr\""].into_iter().for_each(check_switch_table);
}

fn check_switch_table(section: &str) {
    let t = P::new();
    let unit = |padding: usize| {
        let source = format!(
            ".text\n.globl entry\nentry: ret\n\
             .Lfirst: ret\n\
             .Lsecond: mov $42,%eax; ret; nop; nop\n\
             .globl after\nafter: mov $7,%eax; ret\n.fill {padding},1,0x90\n\
             .section {section}\n.globl table\n\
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

/// A jump at a name's old address runs only if that address is code.
#[test]
fn data_that_becomes_a_function_leaves_no_jump_behind() {
    skip_unless!(tools());
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    t.cc_flags(X64, "main.s", ".text\n.globl entry\nentry: ret\n.data\n.globl pointer\npointer: .quad subject\n", &[]);
    let member = |source: &str| {
        t.cc_flags(X64, "member.s", source, &[]);
        let _ = std::fs::remove_file(t.path("members.lib"));
        run(command_in("llvm-ar", t.path("")).args(["crsD", "members.lib", "member.obj"]));
    };
    let inputs = ["main.obj", "members.lib"];
    let exports = ["/export:pointer,DATA"];
    member(".data\n.globl subject\nsubject: .quad 1,2,3,4\n");
    link(&t, &inputs, &exports);
    member(".text\n.globl subject\nsubject: mov $42,%eax; ret\n");
    link(&t, &inputs, &exports);
    let image = t.path("app.exe");
    let pointer = u64::from_le_bytes(read_at_rva(&image, export_rva(&image, "pointer"), 8).try_into().unwrap());
    assert_eq!(read_at_rva(&image, pointer - 0x1_4000_0000, 6), RETURNS_42);
}

/// `/alternatename:__imp_target=mine` makes `__imp_target` the program's own
/// `mine`, not a pointer the linker fills in: moving `target` leaves it alone.
#[test]
fn an_alternate_name_of_an_import_pointer_is_not_filled_in() {
    skip_unless!(tools());
    let t = P::new();
    let main = ".text\n.globl entry\nentry: ret\n.data\n.quad __imp_target\n.comm mine,16,3\n";
    t.cc_flags(X64, "main.s", main, &[]);
    let unit = |padding: usize| {
        let source = format!(
            ".data\n.quad mine\n.section .rdata,\"dr\",discard,target\n.globl target\n.p2align 3\n\
             target: .quad 1\n.fill {padding},8,9\n"
        );
        t.cc_flags(X64, "unit.s", &source, &[]);
    };
    let exports = ["/alternatename:__imp_target=mine", "/export:mine,DATA", "/export:target,DATA"];
    let state = || {
        let image = t.path("app.exe");
        (export_rva(&image, "target"), read_at_rva(&image, export_rva(&image, "mine"), 16))
    };
    unit(3);
    link(&t, &["main.obj", "unit.obj"], &exports);
    link(&t, &["main.obj", "unit.obj"], &exports);
    let (before, _) = state();
    unit(50);
    let log = link(&t, &["main.obj", "unit.obj"], &exports);
    assert!(log.contains("patch-link"), "{log}");
    let (after, mine) = state();
    assert_ne!(before, after, "`target` did not move");
    assert_eq!(mine, [0; 16]);
}
