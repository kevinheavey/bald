//! An ANY COMDAT a patch kept in a later object when an earlier one gained an
//! identical copy: a full link keeps the earlier copy, so neither may change
//! in a patch.
use crate::support::link_retained;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, pe_section_bytes, read_at_rva, tools};

const BASE: u64 = 0x1_4000_0000;

/// The value of the `.rdata` COMDAT `shared` that `.data`'s first pointer
/// names.
fn shared(image: &std::path::Path) -> u32 {
    let data = pe_section_bytes(image, b".data");
    let pointer = u64::from_le_bytes(data[..8].try_into().unwrap());
    u32::from_le_bytes(read_at_rva(image, pointer - BASE, 4).try_into().unwrap())
}

#[test]
fn a_later_copy_kept_beside_an_earlier_one_may_not_change() {
    skip_unless!(tools());
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let entry = t.cc_target(target, "entry.s", ".text\n.globl entry\nentry: ret\n.data\n.quad shared\n");
    let copy = |value: u32| format!(".section .rdata,\"dr\",discard,shared\n.globl shared\nshared: .long {value}\n");
    // The earlier object gains a copy alike the later one's, which then
    // changes: a full link keeps the earlier copy throughout.
    for (generation, (early, late)) in [(None, 2), (Some(2), 2), (Some(2), 5), (Some(2), 7)].into_iter().enumerate() {
        let early = t.cc_target(
            target,
            "early.s",
            &format!(".data\n.long {generation}\n{}", early.map_or(String::new(), copy)),
        );
        let late = t.cc_target(target, "late.s", &copy(late));
        let link = |fresh: bool| {
            let output = link_retained(&t, &[&entry, &early, &late], fresh);
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "generation {generation}: {log}");
            log
        };
        let log = link(false);
        if generation == 1 {
            assert!(log.contains("patch-link"), "an identical copy patches: {log}");
        }
        link(true);
        let [warm, fresh] = ["warm.exe", "fresh.exe"].map(|image| shared(&t.path(image)));
        assert_eq!(warm, fresh, "generation {generation}: {log}");
        assert_eq!(warm, 2, "generation {generation}");
    }
}

#[test]
fn an_earlier_copy_beside_the_kept_one_may_not_change() {
    skip_unless!(tools());
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let copy = |value: u32| format!(".section .rdata,\"dr\",discard,shared\n.globl shared\nshared: .long {value}\n");
    let object = |name: &str, held: Option<u32>| {
        t.cc_target(target, &format!("{name}.s"), &format!(".data\n.long 1\n{}", held.map_or(String::new(), copy)))
    };
    let entry = t.cc_target(target, "entry.s", ".text\n.globl entry\nentry: ret\n.data\n.quad shared\n");
    let [kept, last] = [object("kept", Some(2)), object("last", None)];
    // The image keeps the copy of `kept`; `early` then gains one, which is a
    // full link's choice, and `last` one that no link chooses.
    for (generation, (early, after, patches)) in [
        (None, None, false),
        (Some(2), None, true),
        (Some(2), Some(2), true),
        (Some(2), Some(3), true),
        (Some(6), Some(3), false),
    ]
    .into_iter()
    .enumerate()
    {
        let early = object("early", early);
        object("last", after);
        let log = |fresh: bool| {
            let output = link_retained(&t, &[&entry, &early, &kept, &last], fresh);
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "generation {generation}: {log}");
            log
        };
        let warm = log(false);
        assert_eq!(warm.contains("patch-link"), patches, "generation {generation}: {warm}");
        log(true);
        let [warm, fresh] = ["warm.exe", "fresh.exe"].map(|image| shared(&t.path(image)));
        assert_eq!(warm, fresh, "generation {generation}");
    }
}
