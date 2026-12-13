#[kani::proof]
fn alias_keeps_raw_intersection() {
    let (rva, file, raw, size, offset): (u64, u64, u64, u64, u64) = kani::any();
    let mut source = super::OutSec {
        number: None,
        name: Vec::new(),
        chars: 0,
        align: 1,
        size,
        rva: 0,
        file_off: 0,
        has_raw: kani::any(),
        initialized_size: kani::any(),
    };
    let ok = super::place_alias(&mut source, rva, file, raw, offset).is_ok();
    let start = u128::from(offset);
    let end = start + u128::from(size);
    let limit = u128::from(u64::MAX);
    assert_eq!(ok, start + u128::from(rva) <= limit && start + u128::from(file) <= limit);
    if ok {
        assert_eq!(u128::from(source.rva), start + u128::from(rva));
        assert_eq!(u128::from(source.file_off), start + u128::from(file));
        assert_eq!(u128::from(source.raw_size()), end.min(u128::from(raw)).saturating_sub(start));
        assert_eq!(source.has_raw, raw > offset);
        kani::cover!(raw == offset && size > 0, "begins at raw end");
        kani::cover!(raw > offset && raw - offset == 1 && size > 1, "last raw byte");
    }
}
