// Unpatched image backed by one contiguous byte slice. Bypass the
// dirty-page map, preserving the byte order and all bounds checks.
#[allow(dead_code, reason = "called through kani::stub")]
fn read<'a: 'a>(image: &super::Image<'a>, at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(image.base().get(at..at.checked_add(4)?)?.try_into().ok()?))
}
#[kani::proof]
#[kani::stub(bald_pe_incr_image::image::Image::read_u32, read)]
#[kani::unwind(5)]
fn lower_bound_and_unwind_data() {
    let starts: [u8; 3] = kani::any();
    kani::assume(starts[0] <= starts[1] && starts[1] <= starts[2]);
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a <= b);
    let arm64: bool = kani::any();
    let packed = arm64 && kani::any();
    let size = if arm64 { 8 } else { 12 };
    let mut bytes = [0; 40];
    let data: u32 = kani::any();
    bytes[36..].copy_from_slice(&data.to_le_bytes());
    for i in 0..3 {
        bytes[i * size] = starts[i];
        bytes[(i + 1) * size - 4] = if packed { 1 } else { 64 };
    }
    let image = super::Image::new(&bytes);
    let source = super::Records { image: &image, arm64, table: Some((0, 3 * size)), outputs: vec![(64, 36, 4)] };
    let found = source.within(a.into(), b.into()).unwrap();
    let mut n = 0;
    for first in starts {
        if (a..b).contains(&first) {
            let row = &found[n];
            assert_eq!(row.begin, u64::from(first));
            assert_eq!(row.data, (!packed).then_some(64));
            assert_eq!(row.alone, packed || if arm64 { data & (1 << 20) == 0 } else { data & 248 == 0 });
            n += 1;
        }
    }
    assert_eq!(n, found.len());
    kani::cover!(packed && n == 2 && starts[0] == starts[1], "duplicate packed starts");
}
