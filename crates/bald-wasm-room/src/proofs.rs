use super::{FRAMING, Section, code_room, code_span};
fn read(field: &[u8]) -> usize {
    let mut v = 0;
    for i in 0..5 {
        assert_eq!(field[i] >= 128, i < 4);
        v |= usize::from(field[i] & 127) << (i * 7);
    }
    v
}
fn check<const DATA: bool>() {
    let mut bytes: [u8; 6] = kani::any();
    if DATA && bytes[0] >= 128 {
        bytes[1] &= 127;
    }
    let start = if DATA { if bytes[0] >= 128 { 2 } else { 1 } } else { 0 };
    let size = usize::from(kani::any::<u8>() % 5);
    let s = Section { id: if DATA { 11 } else { 10 }, start: 0, payload: 0, end: start + size };
    let mut out = Vec::with_capacity(15);
    super::push_padded::<DATA>(&mut out, &bytes, s).unwrap();
    assert_eq!(out[0], s.id);
    assert_eq!(read(&out[1..]) + 6, out.len());
    if DATA {
        let count = usize::from(bytes[0] & 127) + if start == 2 { usize::from(bytes[1]) * 128 } else { 0 };
        assert_eq!(read(&out[6..]), count);
    }
    kani::cover!(size == 4 && (!DATA || start == 2), "maximum payload and framing");
    assert_eq!(&out[if DATA { 11 } else { 6 }..], &bytes[start..start + size]);
}
#[kani::proof]
#[kani::unwind(6)]
fn padded_data() {
    check::<true>();
}
#[kani::proof]
#[kani::unwind(6)]
fn padded_code() {
    check::<false>();
}

#[kani::proof]
#[kani::unwind(6)]
fn step_is_minimal_and_monotone() {
    let [a, b] = kani::any::<[u32; 2]>().map(|x| x as usize);
    kani::assume(a <= b);
    let wanted = |x: usize| x * 5 / 4 + 65536;
    let goal = wanted(a);
    let power = 1usize << goal.ilog2();
    let step = power / 4;
    let expected = goal.div_ceil(step) * step;
    assert_eq!(a + FRAMING + code_room(a), expected);
    let next = code_span(b);
    assert!(next >= expected);
    assert_eq!(next == expected, wanted(b) <= expected);
    kani::cover!(goal.is_power_of_two() && a != 0, "exact power");
}
