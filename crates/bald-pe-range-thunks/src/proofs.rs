use super::{
    BranchAddend, Context, OutSec, OutputSectionId, RangeThunk, RelocationSite, Result, SharedMut,
    arm64_branch_offset_fits, bail, fits_signed, int_context, thunk_bytes, write_arm64_range_thunk,
};

pub(super) struct RangeThunks([(RelocationSite, RangeThunk); 2]);
impl RangeThunks {
    fn get(&self, key: &RelocationSite) -> Option<&RangeThunk> {
        self.0.iter().find(|(id, _)| id == key).map(|(_, entry)| entry)
    }
}

include!("route.rs");

// Decode ADRP + ADD + BR independently of the instruction-field encoders.
fn destination(code: &[u8; 12], pc: u64) -> u64 {
    let adr = u32::from_le_bytes(code[0..4].try_into().unwrap());
    let add = u32::from_le_bytes(code[4..8].try_into().unwrap());
    let br = u32::from_le_bytes(code[8..].try_into().unwrap());
    assert!(adr & 0x9f00_001f == 0x9000_0010);
    assert!(add & 0xffc0_03ff == 0x9100_0210);
    assert!(br == 0xd61f_0200);
    let immediate = ((adr >> 29) & 3) | (((adr >> 5) & 0x7ffff) << 2);
    let pages = i64::from((immediate << 11) as i32 >> 11);
    (pc & !4095).wrapping_add_signed(pages * 4096) + u64::from((add >> 10) & 4095)
}

#[allow(dead_code, reason = "used by kani::stub")]
fn skip_diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[allow(dead_code, reason = "used by kani::stub")]
fn overflow(_: std::num::TryFromIntError, _: String) -> anyhow::Error {
    anyhow::Error::msg("overflow")
}

#[allow(dead_code, reason = "used by kani::stub")]
fn skip_error_drop(_: &mut anyhow::Error) {}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::fmt::format, skip_diagnostic)]
#[kani::stub(bald_error::implementation::integer_context_message, overflow)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, skip_error_drop)]
fn two_reserved_sites_have_one_writer_and_one_destination() {
    let out = OutputSectionId::from_usize_unchecked(0);
    let section = OutSec {
        number: None,
        name: vec![],
        chars: 0,
        align: 4,
        size: 12,
        rva: 0x14000,
        file_off: 0,
        has_raw: true,
        initialized_size: None,
    };
    let sites = [0x10000u64, 0x17ffc];
    let writer = usize::from(kani::any::<bool>());
    let addend = kani::any::<i32>() & !3;
    let effective = u64::from(kani::any::<u32>() & !3);
    let target = effective.wrapping_sub_signed(i64::from(addend));
    let id = |i| RelocationSite::from_indices_unchecked(0, 0, i);
    let checked = BranchAddend::new(addend).expect("mask clears both low bits");
    let thunks = RangeThunks([0, 1].map(|i| (id(i), RangeThunk::from_addend(out, 0, checked, i == writer))));
    // Observe each site's effects in isolation. Identical redundant stores
    // would otherwise be invisible after both sites finish.
    let initial: [[u8; 12]; 2] = kani::any();
    let mut effects = initial;
    let reaches = |site: u64| i16::try_from(effective as i64 - site as i64).is_ok();
    for i in 0..2 {
        let Ok(rva) = route(
            SharedMut::new(&mut effects[i]),
            &thunks,
            std::slice::from_ref(&section),
            (id(i), 16),
            sites[i],
            target,
        ) else {
            panic!()
        };
        let delta = rva.wrapping_add_signed(i64::from(addend)).wrapping_sub(sites[i]) as i64;
        assert!(i16::try_from(delta).is_ok() && delta % 4 == 0);
        let branch = sites[i].wrapping_add_signed(i64::from(delta as i16));
        let expected = if reaches(sites[i]) { effective } else { section.rva };
        assert!(branch == expected);
    }
    let probe = kani::any_where(|k: &usize| *k < 12);
    assert!(effects[1 - writer][probe] == initial[1 - writer][probe]);
    assert!(destination(&effects[writer], section.rva) == effective);
    kani::cover!(writer == 0 && reaches(sites[0]) && !reaches(sites[1]), "near writer, far peer");
    kani::cover!(writer == 1 && reaches(sites[1]) && !reaches(sites[0]), "other writer, far peer");
    kani::cover!(effective == sites[0] - 32768, "most negative direct displacement");
    kani::cover!(effective == sites[1] + 32768, "first positive overflow");
    kani::cover!(effective < 4096 && addend < 0, "negative page and addend");
}
