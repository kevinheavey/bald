//! Table entries, such as initializers, that go with a COMDAT which section
//! GC leaves out once nothing uses it.
use crate::support::assemble_for;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_pe::pe::{P, pe_section_bytes};
use std::process::Command;

/// The initializer table of a link, fresh or after the last one, and its log.
fn initializers(t: &P, fresh: bool) -> (Vec<u8>, String) {
    let (mut table, log) = section(t, &["entry.obj", "kept.obj"], b".CRT", fresh);
    table.retain(|&byte| byte != 0);
    (table, log)
}

/// A section of a link, fresh or after the last one, and the link's log.
fn section(t: &P, inputs: &[&str], name: &[u8], fresh: bool) -> (Vec<u8>, String) {
    let image = t.path(if fresh { "fresh.exe" } else { "app.exe" });
    let output = Command::new(bald_executable())
        .args(["--no-fork", "--stats", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/incremental"])
        .args(["/debug", "/opt:ref,noicf"])
        .arg(format!("/out:{}", image.display()))
        .args(inputs.iter().map(|input| t.path(input)))
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .checked_output();
    (pe_section_bytes(&image, name), String::from_utf8(output.stderr).unwrap())
}

/// The program runs whatever is in its initializer table: an edit that stops
/// calling a function of another object must also drop the initializer that is
/// associated with it, or with one that only it calls.
#[test]
fn an_initializer_goes_with_the_function_an_edit_no_longer_calls() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, body: &str| assemble_for(&t, "x86_64-pc-windows-msvc", name, body);
    let entry = |body: &str| object("entry", &format!(".text\n.globl entry\nentry: {body}\nret\n"));
    // `init` gives 0x11 and `/INCLUDE`d `own` 0x22, which stays in any case.
    let kept = |init: &str| {
        format!(
            ".section .text,\"xr\",discard,outer\n.globl outer\nouter: call inner\nret\n\
             .section .text,\"xr\",discard,inner\n.globl inner\ninner: ret\n{init}\
             .section .text,\"xr\",discard,own\n.globl own\nown: ret\n\
             .section .CRT$XCU,\"dr\",associative,own\n.quad 0x22\n\
             .section .drectve,\"yn\"\n.ascii \" /INCLUDE:own\"\n"
        )
    };
    object("kept", &kept(".section .CRT$XCU,\"dr\",associative,inner\n.quad 0x11\n"));
    for (body, table) in [("call outer", &[0x11, 0x22][..]), ("nop", &[0x22]), ("call inner", &[0x11, 0x22])] {
        entry(body);
        let (patched, log) = initializers(&t, false);
        assert_eq!(patched, table, "{body}: {log}");
        assert_eq!(initializers(&t, true).0, table, "{body}");
    }
    entry("call inner\nnop");
    assert!(initializers(&t, false).1.contains("patch-link"));

    // One that stays anyway is no reason for a full link.
    object("kept", &kept(""));
    for body in ["call outer", "nop\ncall outer"] {
        entry(body);
        initializers(&t, false);
    }
    entry("nop");
    let (patched, log) = initializers(&t, false);
    assert_eq!(patched, [0x22]);
    assert!(log.contains("patch-link"), "{log}");
}

/// Initializers run in the order of their objects and sections: one that an
/// edit brings back goes before those that follow it, not after all of them.
#[test]
fn an_initializer_that_comes_back_keeps_its_place_in_the_table() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, body: &str| assemble_for(&t, "x86_64-pc-windows-msvc", name, body);
    let entry = |body: &str| object("entry", &format!(".text\n.globl entry\nentry: {body}\nret\n"));
    object(
        "kept",
        ".section .text,\"xr\",discard,first\n.globl first\nfirst: ret\n\
         .section .CRT$XCU,\"dr\",associative,first\n.quad 0x11\n\
         .section .text,\"xr\",discard,second\n.globl second\nsecond: ret\n\
         .section .CRT$XCU,\"dr\",associative,second\n.quad 0x22\n\
         .section .drectve,\"yn\"\n.ascii \" /INCLUDE:second\"\n",
    );
    for (body, table) in [("nop", &[0x22][..]), ("ret", &[0x22]), ("call first", &[0x11, 0x22])] {
        entry(body);
        let (patched, log) = initializers(&t, false);
        assert_eq!(patched, table, "{body}: {log}");
        assert_eq!(initializers(&t, true).0, table, "{body}");
    }
}

/// The same when many objects stop calling it in one edit, or when the name is
/// also what a weak one stands for: other records say who uses such names.
#[test]
fn an_initializer_goes_with_a_function_that_many_objects_stop_calling() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, body: &str| assemble_for(&t, "x86_64-pc-windows-msvc", name, body);
    object(
        "kept",
        ".section .text,\"xr\",discard,inner\n.globl inner\ninner: ret\n\
         .section .CRT$XCU,\"dr\",associative,inner\n.quad 0x11\n",
    );
    for (users, weak) in [(17, ""), (1, ".weak other\n.set other, inner\n")] {
        let names: Vec<String> = (0..users).map(|user| format!("user{user}")).collect();
        let calls: String = names.iter().map(|name| format!("call {name}\n")).collect();
        object("entry", &format!(".text\n.globl entry\nentry: {calls}ret\n{weak}"));
        let inputs: Vec<String> =
            ["entry", "kept"].into_iter().map(str::to_owned).chain(names.iter().cloned()).collect();
        let inputs: Vec<String> = inputs.iter().map(|name| format!("{name}.obj")).collect();
        let inputs: Vec<&str> = inputs.iter().map(String::as_str).collect();
        for (body, entries) in [("call inner", 1), ("nop", 0)] {
            for name in &names {
                object(name, &format!(".text\n.globl {name}\n{name}: {body}\nret\n"));
            }
            for fresh in [false, true] {
                let (table, log) = section(&t, &inputs, b".CRT", fresh);
                assert_eq!(table.iter().filter(|&&byte| byte == 0x11).count(), entries, "{users} {body}: {log}");
            }
        }
    }
}

/// A program's own table may lie in `.rdata`, between suffixes of its choice.
/// A section that a compiler named after its COMDAT is no table's.
#[test]
fn an_entry_of_a_table_in_rdata_goes_with_the_function_an_edit_no_longer_calls() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, body: &str| assemble_for(&t, "x86_64-pc-windows-msvc", name, body);
    let entry = |body: &str| object("entry", &format!(".text\n.globl entry\nentry: {body}\nret\n"));
    let entries = |fresh: bool| {
        let (rdata, log) = section(&t, &["entry.obj", "kept.obj"], b".rdata", fresh);
        (rdata.windows(8).filter(|&word| word == b"an entry").count(), log)
    };
    for (name, table) in
        [(".rdata$table_m", true), (".rdata$inner", false), (".rdata$r", false), (".debug_frame$inner", false)]
    {
        object(
            "kept",
            &format!(
                ".section .text,\"xr\",discard,inner\n.globl inner\ninner: ret\n\
                 .section {name},\"dr\",associative,inner\n.ascii \"an entry\"\n"
            ),
        );
        for body in ["call inner", "nop\ncall inner"] {
            entry(body);
            assert_eq!(entries(false).0, usize::from(name.starts_with(".rdata")), "{name} {body}");
        }
        entry("nop");
        let (left, log) = entries(false);
        assert_eq!(entries(true).0, 0, "{name}");
        assert_eq!(log.contains("patch-link"), !table, "{name}: {log}");
        assert!(!table || left == 0, "{name}: {log}");
    }
}
