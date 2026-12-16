//! An ANY COMDAT a patch kept in a later object when an earlier one gained an
//! identical copy: a full link keeps the earlier copy, so the later one may
//! not change in a patch.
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
