//! Which descriptor accesses an executable may turn into a load of the offset.
use bald_reloc_scan::tlsdesc_relaxable;

fn relaxable(prefix: u8) -> bool {
    // leaq x@tlsdesc(%rip), %r16 with this REX2 payload.
    tlsdesc_relaxable(&[0xd5, prefix, 0x8d, 0x05, 0, 0, 0, 0], 4, true, false)
}

#[test]
fn rex2_prefix_may_only_extend_the_destination() {
    for destination in [0x08, 0x0c, 0x48, 0x4c] {
        assert!(relaxable(destination), "{destination:#x}");
    }
    // Without W the address is cut to 32 bits. In opcode map 1 these bytes
    // are a `jnl`. A RIP-relative operand has no index or base to extend.
    for other in [0x00, 0x40, 0x88, 0xc8, 0x09, 0x0a, 0x18, 0x28] {
        assert!(!relaxable(other), "{other:#x}");
    }
}
