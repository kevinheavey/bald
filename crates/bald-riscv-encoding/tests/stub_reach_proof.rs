#![cfg(kani)]
use bald_riscv_encoding::{patch_hi20, patch_lo12_i, patch_lo12_s, stubs_reach};

// Signed U immediate plus a signed 12-bit low part.
fn encodable(delta: i64) -> bool {
    delta >= -(1 << 31) - 2048 && delta < (1 << 31) - 2048
}

fn displacement(stubs: u64, slots: u64, index: u64) -> i64 {
    slots.wrapping_sub(stubs).wrapping_sub(8 * index) as i64
}

#[kani::proof]
#[kani::unwind(3)]
fn endpoint_check_guarantees_every_slot() {
    let (stubs, slots, n, i): (u64, u64, u64, u64) = kani::any();
    // Require both tables to fit in address space. Pick any entry, even in a huge table.
    kani::assume(i < n && n <= (u64::MAX - stubs) / 16 && n <= (u64::MAX - slots) / 8);
    let fits = |k| encodable(displacement(stubs, slots, k));
    if stubs_reach(stubs, slots, n) {
        assert!(fits(i));
    } else {
        assert!(!fits(0) || !fits(n - 1));
    }
}

// Reduce the two addresses to a single displacement, independent of reach.
#[kani::proof]
fn displacement_decreases_by_eight() {
    let (stubs, slots, i): (u64, u64, u64) = kani::any();
    kani::assume(i < (u64::MAX - stubs) / 16 && i < (u64::MAX - slots) / 8);
    let pc = stubs + i * 16;
    let target = slots + i * 8;
    assert!(target.wrapping_sub(pc) as i64 == displacement(stubs, slots, i));
}

// Any representable displacement, including those outside stub tables.
#[kani::proof]
fn encode_every_reachable_displacement() {
    let (pc, d): (u64, i64) = kani::any();
    kani::assume(encodable(d));
    let target = pc.wrapping_add_signed(d);
    let (u, j, s): (u32, u32, u32) = kani::any();
    let hi = patch_hi20(u, d);
    let lo = patch_lo12_i(j, d);
    let store = patch_lo12_s(s, d);
    // Decode the instructions as RV64 does, including sign extension of AUIPC.
    let base = pc.wrapping_add_signed(i64::from((hi & !4095) as i32));
    assert!(base.wrapping_add_signed(i64::from(lo as i32 >> 20)) == target);
    let imm = ((store as i32 >> 25) << 5) | ((store as i32 >> 7) & 31);
    assert!(base.wrapping_add_signed(i64::from(imm)) == target);
    assert!((hi ^ u) & 4095 == 0 && (lo ^ j) & 0xfffff == 0 && (store ^ s) & 0x01fff07f == 0);
}
