fn branch<const B: u32, const L: u32>() {
    let (orig, target, site): (u32, u64, u64) = kani::any();
    let limit = 1i128 << (B - 1);
    let mask = ((1u32 << (B - 2)) - 1) << L;
    let decode = |word: u32| {
        let unsigned = i128::from((word & mask) >> L) * 4;
        if unsigned >= limit { unsigned - 2 * limit } else { unsigned }
    };
    let effective = (i128::from(target) + decode(orig)) as u64;
    let delta = i128::from(effective) - i128::from(site);
    let got = super::branch_word::<B, L>(orig, target, site);
    assert_eq!(got.is_ok(), delta % 4 == 0 && (-limit..limit).contains(&delta));
    if let Ok(word) = got {
        assert_eq!(word & !mask, orig & !mask);
        assert_eq!(decode(word), delta);
    } else {
        assert_eq!(got, Err(delta));
    }
    kani::cover!(delta == -limit, "minimum displacement");
    kani::cover!(delta == limit - 4, "maximum displacement");
}
#[kani::proof]
fn branch14() {
    branch::<16, 5>();
}
#[kani::proof]
fn branch19() {
    branch::<21, 5>();
}
#[kani::proof]
fn branch26() {
    branch::<28, 0>();
}

#[kani::proof]
fn scaled_load_keeps_low_page_bytes() {
    let (orig, offset): (u32, u64) = kani::any();
    let wide = orig & (1 << 26) != 0 && orig & (1 << 23) != 0;
    kani::assume(!wide || orig >> 30 == 0);
    let size = if wide { 16 } else { 1u64 << (orig >> 30) };
    let got = super::load_word(orig, offset);
    assert_eq!(got.is_some(), offset % size == 0);
    if let Some(word) = got {
        let bytes = |w: u32| u64::from((w >> 10) & 4095) * size;
        assert_eq!(word & !(4095 << 10), orig & !(4095 << 10));
        assert_eq!(bytes(word), (bytes(orig) + offset % 4096) % 4096);
        kani::cover!(wide && bytes(word) < bytes(orig) && bytes(orig) < 4096, "SIMD page carry");
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn sorted_sites_round_trip() {
    let off: [u16; 3] = kani::any();
    let kind: [u16; 3] = kani::any();
    let base = u64::from(kani::any::<u32>() & 0xffff_e000);
    let sites: [_; 3] = std::array::from_fn(|i| (base + u64::from(off[i] & 8191), 1 + kind[i] % 15));
    kani::assume(sites[0].0 <= sites[1].0 && sites[1].0 <= sites[2].0);
    let mut cursor = 0;
    let mut blocks = 0;
    while cursor < 3 {
        let start = cursor;
        let mut words = [0u16; 4];
        let mut count = 0;
        let Ok((page, bytes)) = super::next_block(&sites, &mut cursor, |e| {
            words[count] = e;
            count += 1;
        }) else {
            panic!()
        };
        assert_eq!(page % 4096, 0);
        assert!(cursor > start && cursor <= 3);
        assert_eq!(bytes as usize, 8 + count * 2);
        assert_eq!(bytes % 4, 0);
        assert_eq!(count, (cursor - start).next_multiple_of(2));
        for i in start..cursor {
            let word = words[i - start];
            assert_eq!((u64::from(page) + u64::from(word & 4095), word >> 12), sites[i]);
        }
        if count > cursor - start {
            assert_eq!(words[count - 1], 0);
        }
        blocks += 1;
    }
    assert_eq!(blocks, if off[0] & 4096 == off[2] & 4096 { 1 } else { 2 });
    kani::cover!(blocks == 2, "two pages");
}
#[kani::proof]
#[kani::unwind(3)]
fn reject_invalid_blocks() {
    let kind: u16 = kani::any();
    kani::assume(kind >= 16);
    assert!(matches!(super::next_block(&[(0,kind)],&mut 0,|_|{}),Err(super::BlockError::Kind(k)) if k==kind));
    assert!(matches!(super::next_block(&[(1u64 << 32, 1)], &mut 0, |_| {}), Err(super::BlockError::Page(_))));
}
