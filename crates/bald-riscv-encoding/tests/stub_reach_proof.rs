#![cfg(kani)]
use bald_riscv_encoding::{patch_hi20, patch_lo12_i, patch_lo12_s, stubs_reach};

#[kani::proof]
#[kani::unwind(3)]
fn endpoint_check_guarantees_every_slot() {
    let (stubs, slots, n, i): (u64, u64, u64, u64) = kani::any();
    // Require both tables to fit in address space. Pick any entry, even in a huge table.
    kani::assume(i < n && n <= (u64::MAX - stubs) / 16 && n <= (u64::MAX - slots) / 8);
    if !stubs_reach(stubs, slots, n) {
        // The signed U immediate is a multiple of 4096. Its range expands
        // by [-2048, 2047] when the signed low immediate is added.
        let fits = |k: u64| {
            let delta = (slots + k * 8).wrapping_sub(stubs + k * 16) as i64;
            delta >= -(1 << 31) - 2048 && delta < (1 << 31) - 2048
        };
        assert!(!fits(0) || !fits(n - 1));
        return;
    }
    let pc = stubs + i * 16;
    let target = slots + i * 8;
    let d = target.wrapping_sub(pc) as i64;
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
