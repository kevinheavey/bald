#[kani::proof]
#[kani::unwind(18)]
fn plt_destinations() {
    let (plt, entry, slot): (u64, u64, u64) = kani::any();
    kani::assume(plt <= u64::MAX - 32 && entry <= u64::MAX - 32);
    let now: bool = kani::any();
    let index: u32 = kani::any();
    let fits = |at: u64, target: u64| i32::try_from(i128::from(target) - i128::from(entry + at)).is_ok();
    kani::assume(
        fits(7, slot) && if now { fits(12, plt) } else { fits(12, plt + 32) && fits(17, plt + 18) && fits(27, plt) },
    );
    let mut bytes = [0u8; 33];
    super::write_x86_64_entry(&mut bytes, [plt, entry, slot], index.into(), now);
    let read = |i: usize| i32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]);
    let dest = |i: usize| (entry + i as u64 + 4).wrapping_add_signed(i64::from(read(i)));
    assert_eq!(dest(3), slot);
    let lazy = super::x86_64_lazy_slot(entry, now);
    if now {
        assert_eq!(lazy, 0);
        assert_eq!(dest(8), plt);
        assert_eq!(bytes[7], 0xe9);
    } else {
        assert_eq!(lazy, entry + 17);
        assert_eq!((bytes[7], bytes[12], bytes[17], bytes[22]), (0xe8, 0xe9, 0x68, 0xe9));
        assert_eq!((dest(8), dest(13), dest(23)), (plt + 32, plt + 18, plt));
        assert_eq!(read(18) as u32, index);
    }
    let i: usize = kani::any();
    kani::assume(i >= super::plt_geometry(true, now).1 as usize && i <= 32);
    assert_eq!(bytes[i], 0);
    kani::cover!(!now && slot < entry, "negative lazy GOT displacement");
}
