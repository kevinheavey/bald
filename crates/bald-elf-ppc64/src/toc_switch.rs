//! Thunk keys of a link with several TOCs: a call that leaves its caller's
//! TOC names both TOCs as well as its target, since the thunk moves r2 from
//! one to the other.

use crate::{Abi, BCTR, MTCTR_R12, STD_R2_24_R1, STD_R2_40_R1, fits_ha, ha, lo};

/// Bit 62 without bit 63 marks a key: no user or kernel address has it.
const TAG: u64 = 1 << 62;
const TO_SHIFT: u32 = 51;
const FROM_SHIFT: u32 = 40;
const TOC_MASK: u64 = (1 << 11) - 1;
const LOAD: u64 = 2;

/// Addresses a key can name lie below this.
pub const ADDRESS_LIMIT: u64 = 1 << FROM_SHIFT;
/// The TOCs a key can name.
pub const MAX_TOCS: usize = 1 << 11;

/// A call through a thunk that saves the caller's r2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TocSwitch {
    /// The caller's TOC.
    pub from: usize,
    /// The TOC the callee needs. The caller's for one that only clobbers r2.
    pub to: usize,
    /// The callee, or the slot the loader fills for a call through the PLT.
    pub address: u64,
    /// Whether `address` is such a slot (ELFv1: a descriptor), whose target
    /// sets up its own TOC pointer.
    pub load: bool,
}

impl TocSwitch {
    /// The thunk key of this call.
    pub const fn key(self) -> u64 {
        TAG | (self.to as u64 & TOC_MASK) << TO_SHIFT
            | (self.from as u64 & TOC_MASK) << FROM_SHIFT
            | (self.address & (ADDRESS_LIMIT - 1) & !3)
            | if self.load { LOAD } else { 0 }
    }

    /// The call a thunk key stands for, if it is one of these.
    #[inline]
    pub const fn of(key: u64) -> Option<Self> {
        if key >> 62 != 1 {
            return None;
        }
        Some(Self {
            from: (key >> FROM_SHIFT & TOC_MASK) as usize,
            to: (key >> TO_SHIFT & TOC_MASK) as usize,
            address: key & (ADDRESS_LIMIT - 1) & !3,
            load: key & LOAD != 0,
        })
    }

    /// Whether the thunk at `at` ends in a `b` to its target.
    const fn branches(self, at: u64) -> bool {
        let v = self.address.wrapping_sub(at + 12) as i64;
        !self.load && v >= -(1 << 25) && v < 1 << 25
    }

    /// The bytes of the thunk at `at`.
    pub const fn len(self, at: u64, v1: bool) -> usize {
        match (self.load, self.branches(at)) {
            (true, _) => 4 * if v1 { 7 } else { 5 },
            (_, true) => 16,
            (_, false) => 28,
        }
    }

    /// The 16-byte slots [`Self::len`] takes, for a layout that is final.
    pub const fn slots(self, at: u64) -> u64 {
        if self.branches(at) { 1 } else { 2 }
    }

    /// [`Self::slots`] while the islands around the thunk can still grow.
    pub const fn slots_bound(self, at: u64) -> u64 {
        if !self.load && self.address.abs_diff(at) < 1 << 23 { 1 } else { 2 }
    }

    /// The thunk at `at` and its length, with r2 by TOC in `tocs`; `None`
    /// when r2 cannot be moved that far or the target is out of its reach.
    pub fn code<A: Abi>(self, at: u64, tocs: &[u64]) -> Option<([u8; 48], usize)> {
        let (from, to) = (*tocs.get(self.from)?, *tocs.get(self.to)?);
        let save = if A::V1 { STD_R2_40_R1 } else { STD_R2_24_R1 };
        // `addis rt, r2, v@ha`.
        let high = |rt: u32, v: u64| 0x3c02_0000 | rt << 21 | u32::from(ha(v));
        // `addi rt, rt, v@l`.
        let low = |rt: u32, v: u64| 0x3800_0000 | rt << 21 | rt << 16 | u32::from(lo(v));
        let (moved, reach) = (to.wrapping_sub(from), self.address.wrapping_sub(if self.load { from } else { to }));
        let branches = self.branches(at);
        if !fits_ha(moved as i64) || !branches && !fits_ha(reach as i64) {
            return None;
        }
        let words: &[u32] = match (self.load, A::V1) {
            // std r2; the descriptor's address in r11; its two words.
            (true, true) => &[save, high(11, reach), low(11, reach), 0xe98b_0000, 0xe84b_0008, MTCTR_R12, BCTR],
            // std r2; ld r12, slot; mtctr r12; bctr.
            (true, false) => &[save, high(12, reach), 0xe98c_0000 | u32::from(lo(reach) & 0xfffc), MTCTR_R12, BCTR],
            // std r2; the callee's TOC pointer in r2; b callee.
            _ if branches => {
                let distance = self.address.wrapping_sub(at + 12) as u32 & 0x03ff_fffc;
                &[save, high(2, moved), low(2, moved), 0x4800_0000 | distance]
            }
            // The same, with the callee's address from its TOC pointer.
            _ => &[save, high(2, moved), low(2, moved), high(12, reach), low(12, reach), MTCTR_R12, BCTR],
        };
        let mut code = [0u8; 48];
        for (out, word) in code.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            A::put32(out, *word);
        }
        Some((code, words.len() * 4))
    }
}

#[test]
fn keys_round_trip_and_leave_addresses_alone() {
    for load in [false, true] {
        let call = TocSwitch { from: 2047, to: 5, address: ADDRESS_LIMIT - 4, load };
        assert_eq!(TocSwitch::of(call.key()), Some(call));
    }
    for address in [0, 0x1000_0000, 0xf_ffff_ffff_fffe, 0xc000_0000_0000_1001, u64::MAX] {
        assert_eq!(TocSwitch::of(address), None);
    }
}

#[test]
fn code_matches_its_length_and_moves_r2() {
    use crate::{V1, V2};
    let tocs = [0x1002_8000, 0x1003_8100];
    let words = |code: &[u8], want: &[u32]| {
        assert!(code.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).eq(want.iter().copied()));
    };
    let near = TocSwitch { from: 0, to: 1, address: 0x1000_0800, load: false };
    let (code, len) = near.code::<V2>(0x1000_0400, &tocs).unwrap();
    assert_eq!(len, near.len(0x1000_0400, false));
    // std r2,24(r1); addis r2,r2,1; addi r2,r2,0x100; b .+0x3f4
    words(&code[..len], &[STD_R2_24_R1, 0x3c42_0001, 0x3842_0100, 0x4800_03f4]);
    let far = TocSwitch { address: 0x1400_0800, ..near };
    let (code, len) = far.code::<V2>(0x1000_0400, &tocs).unwrap();
    assert_eq!((len, far.slots(0x1000_0400)), (28, 2));
    // addis r12,r2,0x3fd; addi r12,r12,-0x7900
    words(&code[12..20], &[0x3d82_03fd, 0x398c_8700]);
    for (v1, at) in [(false, 0x1000), (true, 0x1000)] {
        let slot = TocSwitch { from: 1, to: 1, address: 0x1005_0010, load: true };
        let len = if v1 { slot.code::<V1>(at, &tocs) } else { slot.code::<V2>(at, &tocs) }.unwrap().1;
        assert_eq!(len, slot.len(at, v1));
        assert!(len as u64 <= 16 * slot.slots(at) && slot.slots(at) <= slot.slots_bound(at));
    }
    // r2 does not move 2 GiB.
    assert_eq!(near.code::<V2>(0x1000_0400, &[0, 1 << 32]), None);
}
