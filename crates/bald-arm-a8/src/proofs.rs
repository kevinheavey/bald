use super::Branch;
#[kani::proof]
fn thumb_branch_roundtrip() {
    let at: u64 = kani::any();
    kani::assume(at % 2 == 0 && at <= u64::MAX - 4);
    let kind = match kani::any::<u8>() {
        0 => Branch::B,
        1 => Branch::Bl,
        2 => Branch::Blx,
        _ => {
            let cond: u32 = kani::any();
            kani::assume(cond < 14);
            Branch::Bcc(cond)
        }
    };
    let target: u64 = kani::any();
    let align = if kind == Branch::Blx { 4 } else { 2 };
    kani::assume(target % align == 0);
    let pc = (at + 4) / align * align;
    let delta = target.wrapping_sub(pc) as i64;
    let reach = if matches!(kind, Branch::Bcc(_)) { 1 << 20 } else { 1 << 24 };
    let encoded = super::encode(kind, at, target);
    assert_eq!(encoded.is_some(), (-reach..reach).contains(&delta));
    if let Some((a, b)) = encoded {
        let big: bool = kani::any();
        let bytes = |x: u16| if big { x.to_be_bytes() } else { x.to_le_bytes() };
        let [p, q] = bytes(a);
        let [r, s] = bytes(b);
        let word = super::thumb32(&[p, q, r, s], 0, big);
        assert!(super::decode(word, at) == Some((kind, target)));
        kani::cover!(kind == Branch::Blx && at % 4 == 2 && delta == -reach, "BLX lower endpoint");
        kani::cover!(matches!(kind, Branch::Bcc(_)) && delta == reach - 2, "conditional upper endpoint");
    }
}
#[kani::proof]
#[kani::unwind(6)]
fn only_real_page_edge_branches() {
    // The first two halfwords form either two narrow instructions, one branch
    // or one wide nonbranch. The second halfword can resemble a new prefix.
    let first = match kani::any::<u8>() {
        0 => 0xbf00u16,
        1 => 0xf000,
        _ => 0xe800,
    };
    let next = if first == 0xbf00 { 0xbf00 } else { 0xf800 };
    let branch: bool = kani::any();
    let big: bool = kani::any();
    let mut buf = [0; 8];
    for (i, w) in [first, next, 0xf000, if branch { 0xb800 } else { 0x0000 }].into_iter().enumerate() {
        let bytes = if big { w.to_be_bytes() } else { w.to_le_bytes() };
        buf[2 * i] = bytes[0];
        buf[2 * i + 1] = bytes[1];
    }
    let end = usize::from(kani::any::<u8>());
    kani::assume(end <= 8);
    let base = if kani::any() { 0xffa } else { 0xffc };
    let mut hits = 0;
    super::scan(&buf, base, (0, end), big, |off| {
        assert_eq!(off, 4);
        hits += 1;
    });
    assert_eq!(hits, i32::from(base == 0xffa && first == 0xe800 && branch && end == 8));
    kani::cover!(hits == 1, "complete branch after wide nonbranch");
}

// Walk five arbitrary halfwords independently of the byte decoder. Thumb-2
// prefixes 11101, 11110, 11111 consume two halfwords. Only a complete
// 11110 instruction with a branch suffix can trigger the erratum.
#[kani::proof]
#[kani::unwind(6)]
fn page_edge_hits_follow_instruction_boundaries() {
    let halves: [u16; 5] = kani::any();
    let big: bool = kani::any();
    let base = u64::from(kani::any::<u16>() & 4094);
    let end = kani::any_where(|n: &usize| *n <= 10);
    let mut bytes = [0; 10];
    for (i, h) in halves.into_iter().enumerate() {
        let pair = if big { h.to_be_bytes() } else { h.to_le_bytes() };
        bytes[2 * i] = pair[0];
        bytes[2 * i + 1] = pair[1];
    }
    let mut actual = None;
    super::scan(&bytes, base, (0, end), big, |at| {
        assert!(actual.replace(at).is_none());
    });

    let mut expected = None;
    let mut skip = false;
    let mut previous_wide_nonbranch = false;
    let mut false_prefix = false;
    for i in 0..5 {
        let edge = base + 2 * i as u64 == 4094;
        if skip {
            false_prefix |= edge && halves[i] >> 11 == 30 && i + 1 < end / 2 && halves[i + 1] >> 12 == 9;
            skip = false;
            continue;
        }
        if i + 1 >= end / 2 {
            break;
        }
        let suffix = halves[i + 1] >> 12;
        let cond = (halves[i] >> 6) & 15;
        let branch =
            halves[i] >> 11 == 30 && (matches!(suffix, 9 | 11 | 12..=15) || (matches!(suffix, 8 | 10) && cond < 14));
        if edge && branch && previous_wide_nonbranch {
            expected = Some(2 * i);
        }
        skip = halves[i] >> 11 >= 29;
        previous_wide_nonbranch = skip && !branch;
    }
    assert!(actual == expected);
    kani::cover!(false_prefix && actual.is_none(), "wide instruction tail resembles a branch");
    kani::cover!(expected == Some(4) && big, "big endian wide predecessor");
    kani::cover!(expected == Some(6) && !big, "narrow then wide in little endian");
    kani::cover!(end == 9 && base == 4088 && halves[3] >> 11 == 30 && actual.is_none(), "truncated final halfword");
}
