#![cfg(kani)]
use bald_elf_abi::Rela;
use bald_reloc_records::{CompactRela, Relocations};
use std::mem::MaybeUninit;

fn fields(row: Rela) -> (u64, u64, i64) {
    (row.r_offset, row.r_info, row.r_addend)
}

#[kani::proof]
fn exact_domain_and_round_trip() {
    let (offset, info, addend): (u64, u64, i64) = kani::any();
    let encoded = CompactRela::encode(Rela { r_offset: offset, r_info: info, r_addend: addend });
    let fits = offset < 1 << 32
        && info >> 32 < 1 << 20
        && (info as u32) < 1 << 12
        && (-(1i64 << 31)..(1i64 << 31)).contains(&addend);
    assert!(encoded.map(|c| fields(c.decode())) == fits.then_some((offset, info, addend)));
}

// Generate the whole compact domain directly, including negative addends
// and repeated offsets. Neither lookup nor iteration may expose packing.
fn record() -> Rela {
    let (offset, symbol, kind, addend): (u32, u32, u16, i32) = kani::any();
    Rela {
        r_offset: u64::from(offset),
        r_info: (u64::from(symbol & 0xfffff) << 32) | u64::from(kind & 0xfff),
        r_addend: i64::from(addend),
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn borrowed_views_are_interchangeable() {
    let rows = [record(), record(), record()];
    let packed = rows.map(|row| CompactRela::encode(row).unwrap());
    let full = Relocations::Full(&rows);
    let compact = Relocations::Compact(&packed);
    let i: usize = kani::any();
    assert!(compact.get(i).map(fields) == full.get(i).map(fields));
    let mut scratch = MaybeUninit::uninit();
    if i < 3 {
        assert!(fields(*compact.at_with_scratch(i, &mut scratch)) == fields(full.at(i)));
    }
    let end: usize = kani::any();
    let a = full.get_range(i..end);
    let b = compact.get_range(i..end);
    assert!(a.is_some() == b.is_some());
    if let (Some(a), Some(b)) = (a, b) {
        assert!(a.len() == b.len());
        let mut left = a.iter();
        let mut right = b.iter();
        for _ in 0..a.len() {
            let back: bool = kani::any();
            let x = if back { left.next_back() } else { left.next() };
            let y = if back { right.next_back() } else { right.next() };
            assert!(x.map(fields) == y.map(fields));
        }
        assert!(right.next().is_none());
    }
}
