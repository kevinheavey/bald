use super::{EncodingError, encode};

#[kani::proof]
#[kani::unwind(4)]
fn arm64_thunk_decodes_to_exact_target() {
    let (at, target): (u64, u64) = kani::any();
    let distance = i128::from(target) - i128::from(at);
    let page_delta = i128::from(target / 4096) - i128::from(at / 4096);
    let near = (-134217728..134217728).contains(&distance);
    let aligned = at % 4 == 0 && target % 4 == 0;
    let far_ok = (-1048576..1048576).contains(&page_delta);
    let result = encode(at, target);
    assert_eq!(result.is_ok(), aligned && (near || far_ok));
    assert_eq!(matches!(result, Err(EncodingError::Alignment)), !aligned);
    if let Ok(bytes) = result {
        let word = |i: usize| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
        let op = word(0);
        let actual = if near {
            assert_eq!(op >> 26, 5);
            i128::from(at) + i128::from(((op << 6) as i32) >> 6) * 4
        } else {
            assert_eq!(op & 0x9f00001f, 0x90000010);
            assert_eq!(word(4) & 0xffc003ff, 0x91000210);
            assert_eq!(word(8), 0xd61f0200);
            let imm = ((op >> 5 & 0x7ffff) << 2) | (op >> 29 & 3);
            let pages = ((imm << 11) as i32) >> 11;
            (i128::from(at / 4096) + i128::from(pages)) * 4096 + i128::from(word(4) >> 10 & 4095)
        };
        assert_eq!(actual, i128::from(target));
        kani::cover!(distance == 134217728, "first forward long branch");
        kani::cover!(page_delta == -1048576, "last backward page");
    }
}

use super::{AtomId, OutSec, OutputSectionId, REACH, Slot, THUNK_SIZE, code};
use anyhow::{Context, Result};

// The planner supplies two entries, with distinct ownership but one physical
// slot. Substitute only the precomputed site map. Use production routing,
// field addressing, range checks and encoding for each visit.
struct Sites(AtomId, [Slot; 2]);
impl Sites {
    fn get(&self, &(atom, r): &(AtomId, u32)) -> Option<&Slot> {
        if atom == self.0 { self.1.get(r as usize) } else { None }
    }
}

pub(super) struct BranchThunks {
    sites: Sites,
}
include!("route.rs");

#[allow(dead_code, reason = "referenced by kani::stub")]
fn diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}
#[allow(dead_code, reason = "referenced by kani::stub")]
fn discard(_: &mut anyhow::Error) {}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard)]
fn direct_writer_initializes_the_shared_branch_route() {
    let target = u64::from(kani::any::<u32>() & !3);
    let limit = target + (1 << 27);
    let long: bool = kani::any();
    let thunk = if long { limit + 4 } else { limit - 24 };
    let atom = AtomId::from_indices_unchecked(0, 0);
    let out_sec = OutputSectionId::from_usize_unchecked(0);
    let slot = |writes| Slot { out_sec, offset: 4, writes };
    let thunks = BranchThunks { sites: Sites(atom, [slot(true), slot(false)]) };
    let sections = [OutSec {
        segname: String::new(),
        sectname: String::new(),
        flags: 0,
        align_pow2: 2,
        extent: 20u64.into(),
        addr: thunk - 4,
        offset: 4,
        zerofill: false,
        reserved1: 0,
        reserved2: 0,
        parts: vec![],
    }];
    let initial: [u8; 24] = kani::any();
    let mut out = initial;
    let reverse: bool = kani::any();
    let probe = kani::any_where(|i: &usize| *i < 24);
    for writer in [!reverse, reverse] {
        let before = out[probe];
        let place = if writer { limit - 4 } else { limit + 24 };
        let Ok(dest) = route(&mut out, &sections, &thunks, (atom, usize::from(!writer)), place, target) else {
            panic!("valid branch rejected")
        };
        assert!(dest == if writer { target } else { thunk });
        if !writer || !(8..20).contains(&probe) {
            assert!(out[probe] == before);
        }
    }
    std::mem::forget(sections);
    let word = |i: usize| u32::from_le_bytes(out[i..i + 4].try_into().unwrap());
    let op = word(8);
    let decoded = if long {
        assert!(op & 0x9f00001f == 0x90000010);
        assert!(word(12) & 0xffc003ff == 0x91000210 && word(16) == 0xd61f0200);
        let imm = ((op >> 5 & 0x7ffff) << 2) | (op >> 29 & 3);
        let pages = ((imm << 11) as i32) >> 11;
        (i128::from(thunk / 4096) + i128::from(pages)) * 4096 + i128::from(word(12) >> 10 & 4095)
    } else {
        assert!(op >> 26 == 5 && word(12) == 0xd4200000 && word(16) == 0xd4200000);
        i128::from(thunk) + i128::from(((op << 6) as i32) >> 6) * 4
    };
    assert!(decoded == i128::from(target));
    kani::cover!(long && reverse, "forward reference into a long thunk");
    kani::cover!(!long && !reverse, "direct branch via a short thunk");
}
