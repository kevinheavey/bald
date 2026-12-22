use super::{Patch, word};
use bald_parallel_write::image::ImageMut;
#[kani::proof]
fn stub_round_trip() {
    let (site, stub): (u64, u64) = kani::any();
    kani::assume(site % 4 == 0 && stub % 4 == 0 && site <= u64::MAX - 4 && stub <= u64::MAX - 4);
    kani::assume(site.abs_diff(stub) < 1 << 27 && site.abs_diff(stub) >= 8);
    let mut out: [u8; 16] = kani::any();
    let original = word(&out, 0);
    kani::assume(!super::is_adr(original));
    let guard = word(&out, 4);
    super::write(
        &mut ImageMut::new(&mut out),
        0,
        8,
        Patch { site, stub, adr: false, kind: Default::default(), section: 0 },
    );
    let jump = |pc: u64, insn: u32| {
        assert_eq!(insn >> 26, 5);
        pc.wrapping_add_signed(i64::from((insn << 6) as i32 >> 4))
    };
    assert_eq!(jump(site, word(&out, 0)), stub);
    assert_eq!(jump(stub + 4, word(&out, 12)), site + 4);
    assert_eq!(word(&out, 8), original);
    assert_eq!(word(&out, 4), guard);
    kani::cover!(stub < site, "backward stub");
}
#[kani::proof]
#[kani::unwind(6)]
fn adr_replacement() {
    let page = u64::from(kani::any::<u32>()) << 12;
    let address = page + if kani::any() { 0xff8 } else { 0xffc };
    let rd = u32::from(kani::any::<u8>() % 31);
    let imm = kani::any::<u32>() & 0x1fffff;
    let adrp = 0x90000000 | rd | ((imm & 3) << 29) | ((imm >> 2) << 5);
    let load = 0xf9400000 | (rd << 5) | 2;
    let site = if kani::any() { 8 } else { 12 };
    let other = if rd == 1 { 2 } else { 1 };
    let words = [adrp, 0xf9400020 | other, if site == 8 { load } else { 0xd503201f }, load];
    let mut buf = [0u8; 16];
    let bytes = &mut buf;
    for i in 0..4 {
        bytes[4 * i..4 * i + 4].copy_from_slice(&words[i].to_le_bytes());
    }
    let delta = (i64::from((imm << 11) as i32) >> 11) * 4096 - (address - page) as i64;
    let ok = super::adr_fix(&mut ImageMut::new(bytes), site, address + site as u64);
    assert!(ok == (-(1 << 20)..1 << 20).contains(&delta), "reach");
    let new = word(bytes, 0);
    if ok {
        assert!((new & 0x9f00001f) == (0x10000000 | rd), "opcode");
        let signed = ((new >> 5) & 0x7ffff) << 2 | ((new >> 29) & 3);
        assert!(i64::from((signed << 11) as i32 >> 11) == delta, "delta");
    } else {
        assert_eq!(new, adrp);
    }
    for i in 1..4 {
        assert!(word(bytes, i * 4) == words[i], "guard");
    }
    kani::cover!(ok && site == 12 && delta < 0, "four-word negative ADR");
    kani::cover!(!ok, "out of reach");
}
#[kani::proof]
#[kani::unwind(6)]
fn page_skip_matches_linear_scan() {
    let bytes: [u8; 20] = kani::any();
    let w: [u32; 5] = core::array::from_fn(|i| word(&bytes, i * 4));
    let base = 0xff0 + 4 * u64::from(kani::any::<u8>() % 4);
    let end = usize::from(kani::any::<u8>());
    kani::assume(end <= 20);
    let mut expected = [None; 3];
    for i in 0..3 {
        if (base + 4 * i as u64) & 4095 >= 0xff8 && i * 4 + 12 <= end {
            if super::is_843419_sequence(w[i], w[i + 1], w[i + 2]) {
                expected[i] = Some(i * 4 + 8);
            } else if i * 4 + 16 <= end
                && !super::is_branch(w[i + 2])
                && super::is_843419_sequence(w[i], w[i + 1], w[i + 3])
            {
                expected[i] = Some(i * 4 + 12);
            }
        }
    }
    let mut previous = None;
    super::scan_843419(&bytes, base, 0, end, |a, b| {
        assert!(a % 4 == 0 && previous.is_none_or(|p| p < a));
        previous = Some(a);
        assert_eq!(expected[a / 4].take(), Some(b));
    });
    assert_eq!(expected, [None; 3]);
    kani::cover!(previous == Some(4), "hit after skipped word");
}
#[kani::proof]
#[kani::unwind(7)]
fn multiply_filter_matches_aligned_pairs() {
    let bytes: [u8; 12] = kani::any();
    let w: [u32; 3] = core::array::from_fn(|i| word(&bytes, i * 4));
    let end = usize::from(kani::any::<u8>());
    let mut expected =
        [end >= 8 && super::is_835769_sequence(w[0], w[1]), end >= 12 && super::is_835769_sequence(w[1], w[2])];
    let mut last = 0;
    super::scan_835769(&bytes, 0, end, |i| {
        assert!(i % 4 == 0 && i > last);
        last = i;
        assert!(core::mem::take(&mut expected[i / 4 - 1]));
    });
    assert!(!expected[0] && !expected[1], "no filtered pair was missed");
    kani::cover!(last == 8, "second pair passes prefilter");
}
