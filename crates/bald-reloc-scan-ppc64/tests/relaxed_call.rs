//! A ppc64 TLS call the marker before it rewrote.
use bald_elf_ppc64::{R_PPC64_TLSGD, R_PPC64_TLSLD};
use bald_reloc_scan_ppc64::RelaxedCall;

#[test]
fn a_rewritten_marker_drops_only_its_own_call_once() {
    let mut call = RelaxedCall::default();
    // A shared library keeps the sequence: its call stays.
    call.marker(R_PPC64_TLSGD, 0x10, true, false, || true);
    assert!(!call.take(0x10));
    // An executable rewrites it; a Power10 marker sits one byte on.
    call.marker(R_PPC64_TLSLD, 0x21, false, false, || true);
    assert!(!call.take(0x24));
    assert!(call.take(0x20));
    // The mark is spent: a later call at the same place is a call.
    assert!(!call.take(0x20));
    // Without markers throughout the section nothing is rewritten.
    call.marker(R_PPC64_TLSGD, 0x30, false, true, || false);
    assert!(!call.take(0x30));
}
