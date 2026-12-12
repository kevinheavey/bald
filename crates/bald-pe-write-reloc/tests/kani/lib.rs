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
fn ordinary_amd64_rel32_writes_only_representable_displacements() {
    let (target, site, extra): (u64, u64, u16) = kani::any();
    let base = 0x1_4000_0000u64;
    kani::assume(extra <= 5);
    let mut file: [u8; 6] = kani::any();
    let mut expected = file;
    let addend = i32::from_le_bytes([file[1], file[2], file[3], file[4]]);
    let absolute_target = i128::from(base) + i128::from(target) + i128::from(addend);
    let next = i128::from(base) + i128::from(site) + 4 + i128::from(extra);
    let delta = absolute_target - next;
    let fits = (-2_147_483_648..=2_147_483_647).contains(&delta);
    if fits {
        expected[1..5].copy_from_slice(&(delta as i32).to_le_bytes());
    }
    // Dispatch passes the bias as the distance from REL32. The native
    // relative_contract tests run all six forms through public dispatch.
    let field = super::Field::<4>::at(&mut file, 1).unwrap();
    let result = super::write_relative32(field, target, site, extra);
    assert_eq!(result.is_ok(), fits);
    assert_eq!(
        u32::from_le_bytes([file[1], file[2], file[3], file[4]]),
        u32::from_le_bytes([expected[1], expected[2], expected[3], expected[4]])
    );
    assert!(file[0] == expected[0] && file[5] == expected[5]);
    kani::cover!(target > u64::from(u32::MAX) && fits && extra == 5, "wide target with high image base");
    kani::cover!(delta == -2_147_483_648, "minimum");
    kani::cover!(delta == 2_147_483_647, "maximum");
    kani::cover!(delta == -2_147_483_649, "one below minimum");
    kani::cover!(delta == 2_147_483_648, "one above maximum");
}
