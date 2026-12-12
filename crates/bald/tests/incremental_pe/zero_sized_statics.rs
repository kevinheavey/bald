//! A name on an empty `.rdata` section, which another object relocates
//! against, is a boundary a patch keeps: a C marker can mean its neighbour's
//! storage, so a patch moving `.rdata`'s order or alignment residues links
//! in full. A Rust zero-sized static means nothing of its neighbours, and
//! must not stop such a patch: every Rust link has some (`tracing_core`'s
//! `NO_SUBSCRIBER`), and ruff's dev link declined each edit that moved an
//! object's `.rdata` residues.
use crate::support::assemble;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::State;
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, read_at_rva, tools};
use std::process::Command;

fn link(t: &P, marker: &str) -> String {
    let output = Command::new(bald_executable())
        .args([
            "--no-fork",
            "--stats",
            "/incremental",
            "/nodefaultlib",
            "/entry:entry",
            "/subsystem:console",
            "/opt:noref",
            "/safeseh:no",
            "/machine:x64",
        ])
        .arg(format!("/out:{}", t.path("app.exe").display()))
        .args(["consumer.obj", "data.obj", marker].iter().map(|input| t.path(input)))
        .env("BALD_CACHE", t.path("app.cache"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stderr).unwrap()
}

/// The image's pointer to `marker` is where the patch's state says `marker` is.
fn pointer_matches(t: &P) {
    let bytes = std::fs::read(t.path("app.cache.pe-incr")).unwrap();
    let state = State::decode(&bytes).unwrap();
    let Some(Resolved::Defined { rva: marker, .. }) = state.resolve(b"marker") else { panic!("marker undefined") };
    let Some(Resolved::Defined { rva: pointer, .. }) = state.resolve(b"pointer") else { panic!("pointer undefined") };
    let expected = state.image_base + marker;
    assert_eq!(read_at_rva(&t.path("app.exe"), pointer, 8), expected.to_le_bytes());
}

fn edit_moves_rdata_residues(marker: &str) -> String {
    let t = P::new();
    assemble(
        &t,
        "consumer",
        ".text\n.globl entry\nentry: leaq marker(%rip), %rax\nret\n.data\n.globl pointer\npointer: .quad marker\n",
    );
    // `assemble` writes `<name>.obj`; a codegen unit's name is rustc's.
    assemble(&t, "marker", ".section .rdata,\"dr\"\n.globl marker\nmarker:\n");
    if marker != "marker.obj" {
        std::fs::rename(t.path("marker.obj"), t.path(marker)).unwrap();
    }
    // Aligned, so that a length change moves later contributions' residues.
    let data = |bytes: &str| {
        assemble(&t, "data", &format!(".section .rdata,\"dr\"\n.p2align 4\n.globl table\ntable: .byte {bytes}\n"))
    };
    data("1, 2, 3");
    link(&t, marker);
    pointer_matches(&t);
    data("1, 2, 3, 4, 5");
    let log = link(&t, marker);
    // An in-place patch keeps no re-placing state to check against.
    if log.contains("patch-link:") && t.path("app.cache.pe-incr").exists() {
        pointer_matches(&t);
    }
    log
}

#[test]
fn rust_zero_sized_statics_do_not_pin_rdata_topology() {
    skip_unless!(tools());
    let log = edit_moves_rdata_residues("marker.cgu.0.rcgu.o");
    assert!(log.contains("patch-link:") && !log.contains("private boundary"), "{log}");
}

#[test]
fn c_empty_markers_still_pin_rdata_topology() {
    skip_unless!(tools());
    // The re-placing patch refuses; an in-place one may still apply, as the
    // marker keeps its place beside the slot it follows.
    let log = edit_moves_rdata_residues("marker.obj");
    assert!(log.contains("re-placing: private boundary ordering or alignment residues changed in .rdata"), "{log}");
}
