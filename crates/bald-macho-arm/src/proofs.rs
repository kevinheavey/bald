//! Decode the architectural fields independently of the linker's codecs.
//! Sites and destinations are linear 32-bit image addresses. The symbol
//! resolver supplies target mode and address, including any explicit addend.
use super::{
    arm_branch_disp, arm_set_branch_disp, branch_bias, branch_opcode, branch_pc, import_entry, thumb_tail_entry,
};

struct Branch {
    raw: u32,
    thumb: bool,
    call: bool,
    exchange: bool,
    condition: u32,
}

fn instruction() -> Branch {
    let (thumb, call): (bool, bool) = kani::any();
    let exchange = call && kani::any();
    let bits: u32 = kani::any();
    let (raw, condition) = if thumb {
        let fixed = if !call {
            0x9000_f000 // B.W
        } else if exchange {
            0xc000_f000 // BLX
        } else {
            0xd000_f000 // BL
        };
        let fields = if exchange { 0x2ffe_07ff } else { 0x2fff_07ff };
        (fixed | (bits & fields), 14)
    } else if exchange {
        (0xfa00_0000 | (bits & 0x01ff_ffff), 14)
    } else {
        let condition = bits >> 28;
        kani::assume(condition != 15);
        let op = if call { 0x0b00_0000 } else { 0x0a00_0000 };
        ((bits & 0xf0ff_ffff) | op, condition)
    };
    Branch { raw, thumb, call, exchange, condition }
}

fn displacement(word: u32, thumb: bool) -> i64 {
    if thumb {
        let first = word as u16;
        let second = (word >> 16) as u16;
        let negative = first & 0x400 != 0;
        let i1 = (second & 0x2000 != 0) == negative;
        let i2 = (second & 0x0800 != 0) == negative;
        -i64::from(negative) * (1 << 24)
            + i64::from(i1) * (1 << 23)
            + i64::from(i2) * (1 << 22)
            + i64::from(first & 0x3ff) * 4096
            + i64::from(second & 0x7ff) * 2
    } else {
        let half = word >> 24 == 0xfb;
        let negative = word & (1 << 23) != 0;
        -i64::from(negative) * (1 << 25) + i64::from(word & 0x7f_ffff) * 4 + i64::from(half) * 2
    }
}

fn site(thumb: bool) -> i64 {
    let address: u32 = kani::any();
    kani::assume(address <= u32::MAX - 3);
    kani::assume(address % if thumb { 2 } else { 4 } == 0);
    i64::from(address)
}

fn check(branch: &Branch, at: i64, dest: i64, target_thumb: bool) -> bool {
    let pc = match (branch.thumb, target_thumb) {
        (true, false) => at / 4 * 4 + 4,
        (true, true) => at + 4,
        (false, _) => at + 8,
    };
    // A cross-mode branch needs an unconditional call. Direct ARM
    // branches within one mode retain their predicate.
    let legal = branch.thumb == target_thumb || (branch.call && branch.condition == 14);
    let reach = if branch.thumb { 1 << 24 } else { 1 << 25 };
    let fits = dest >= pc - reach && dest < pc + reach && dest % if target_thumb { 2 } else { 4 } == 0;
    let opcode = branch_opcode(branch.raw, branch.thumb, target_thumb);
    assert!(opcode.is_some() == legal);
    let blx = branch.thumb != target_thumb;
    let delta = dest - branch_pc(at + branch_bias(branch.thumb), branch.thumb, target_thumb);
    assert_eq!(delta, dest - pc);
    let result = opcode.and_then(|op| arm_set_branch_disp(op, branch.thumb, blx, i128::from(delta)));
    assert!(result.is_some() == (legal && fits));
    if let Some(word) = result {
        if branch.thumb {
            assert_eq!(word & 0xf800, 0xf000);
            let op = if !branch.call {
                0x9000
            } else if target_thumb {
                0xd000
            } else {
                0xc000
            };
            assert_eq!((word >> 16) & 0xd000, op);
        } else if target_thumb {
            assert_eq!(word >> 25, 0x7d);
        } else {
            assert_eq!(word >> 28, branch.condition);
            assert_eq!((word >> 24) & 15, if branch.call { 11 } else { 10 });
        }
        assert_eq!(pc + displacement(word, branch.thumb), dest);
    }
    result.is_some()
}

#[kani::proof]
fn branch_modes_preserve_targets_and_link_intent() {
    let branch = instruction();
    assert_eq!(arm_branch_disp(branch.raw, branch.thumb), displacement(branch.raw, branch.thumb));
    let at = site(branch.thumb);
    let dest = i64::from(kani::any::<u32>());
    let thumb: bool = kani::any();
    let ok = check(&branch, at, dest, thumb);
    kani::cover!(ok && branch.thumb && !thumb && at % 4 == 2, "Thumb BLX rounds PC down");
    kani::cover!(ok && !branch.thumb && thumb && dest % 4 == 2, "ARM BLX needs H");
    kani::cover!(ok && branch.exchange && branch.thumb == thumb, "BLX becomes BL");
    kani::cover!(ok && !branch.thumb && branch.condition < 14 && !branch.call, "conditional ARM jump");
    kani::cover!(!ok && branch.thumb && !branch.call && !thumb && dest == at + 4, "tail jump cannot exchange");
    kani::cover!(ok && branch.thumb && thumb && dest == at + 4 - (1 << 24), "negative boundary");
    kani::cover!(!ok && !branch.thumb && !thumb && dest == at + 8 + (1 << 25), "positive boundary");
}

#[kani::proof]
fn imported_branches_reach_the_arm_stub_without_changing_link_intent() {
    let branch = instruction();
    let at = site(branch.thumb);
    // Imports resolve to their entry points (no offset into a stub).
    let stub = i64::from(kani::any::<u32>());
    let veneer = i64::from(kani::any::<u32>());
    // A BX PC veneer occupies two words at a word-aligned address.
    kani::assume(veneer % 4 == 0 && veneer <= i64::from(u32::MAX) - 7);
    let present: bool = kani::any();
    let tail = branch.thumb && !branch.call;
    let mut looked_up = false;
    let (entry, target_thumb) = import_entry(branch.raw, branch.thumb, stub as u64, || {
        looked_up = true;
        present.then_some(veneer as u64)
    });
    assert!(target_thumb == tail);
    assert_eq!(looked_up, tail);
    assert_eq!(entry.is_some(), !tail || present);
    kani::cover!(tail && !present, "missing veneer");
    if let Some(address) = entry {
        assert_eq!(address as i64, if tail { veneer } else { stub });
        let direct = check(&branch, at, address as i64, target_thumb);
        kani::cover!(!tail && branch.thumb && direct && !present, "Thumb call skips veneer");
        kani::cover!(!branch.thumb && direct && !branch.call && present, "ARM jump skips veneer");
        if tail {
            let bytes = thumb_tail_entry(address, stub as u64);
            let pc = veneer + 12;
            let fits = stub % 4 == 0 && stub >= pc - (1 << 25) && stub < pc + (1 << 25);
            assert_eq!(bytes.is_some(), fits);
            kani::cover!(!direct && fits, "first hop too far");
            kani::cover!(direct && !fits && stub % 4 == 0, "second hop too far");
            if let Some([a, b, c, d, e, f, g, h]) = bytes {
                // BX PC enters ARM at veneer + 4 and leaves LR intact.
                assert_eq!(u16::from_le_bytes([a, b]), 0x4778);
                assert_eq!(u16::from_le_bytes([c, d]), 0xbf00);
                let jump = u32::from_le_bytes([e, f, g, h]);
                assert_eq!(jump >> 24, 0xea);
                assert_eq!(pc + displacement(jump, false), stub);
                kani::cover!(direct && stub < veneer && at > veneer, "both hops backward");
                kani::cover!(direct && stub > pc && at < veneer, "both hops forward");
            }
        }
    }
}
