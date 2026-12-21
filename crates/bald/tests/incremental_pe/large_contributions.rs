//! A contribution of 16 MiB or more grows in place by a quarter rather than
//! on the slot ladder, and takes no share of the tail reserve: the ladder
//! and the share made an object's 100 MiB array 400 MiB of image, and with
//! `/DEBUG` a 1 GiB one failed the link as too large for a PE.
use crate::support::{assemble, link_incremental};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::State;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, pe_section, read_at_rva, tools};

const SIZE: usize = 32 << 20;

fn table(t: &P, size: usize, fill: u8) {
    let source = format!(
        ".text\n.globl entry\nentry: leaq table(%rip), %rax\nret\n.data\n.globl table\ntable: .fill {size}, 1, {fill}\n"
    );
    assemble(t, "table", &source);
}

#[test]
fn a_large_array_grows_in_place_by_a_quarter() {
    skip_unless!(tools());
    let t = P::new();
    table(&t, SIZE, 1);
    link_incremental(&t, &["table.obj"]);
    let data = pe_section(&t.path("app.exe"), b".data").1.len();
    // The quarter, and the reserve's at most 16 MiB share and 64 KiB.
    assert!(data <= SIZE + SIZE / 4 + (17 << 20), "{data:#x}-byte .data for a {SIZE:#x}-byte array");
    // An edit within the quarter patches the array where it is.
    let grown = SIZE + (1 << 20);
    table(&t, grown, 2);
    let log = link_incremental(&t, &["table.obj"]);
    assert!(log.contains("patch-link:"), "{log}");
    let bytes = std::fs::read(t.path("app.cache.pe-incr")).unwrap();
    let state = State::decode(&bytes).unwrap();
    let Some(Resolved::Defined { rva, .. }) = state.resolve(b"table") else { panic!("table undefined") };
    let image = t.path("app.exe");
    assert_eq!(read_at_rva(&image, rva, 1), [2]);
    assert_eq!(read_at_rva(&image, rva + grown as u64 - 1, 1), [2]);
}
