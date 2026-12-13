#[kani::proof]
#[kani::unwind(5)]
fn wide_terminators_are_whole_code_units() {
    let bytes: [u8; 16] = kani::any();
    let width = if kani::any() { 2 } else { 4 };
    let data = &bytes[..4 * width];
    let zero = |i: usize| {
        let j = i * width;
        bytes[j] == 0 && bytes[j + 1] == 0 && (width == 2 || bytes[j + 2] == 0 && bytes[j + 3] == 0)
    };
    kani::assume(zero(3));
    let mut at = 0;
    let mut count = 0;
    super::wide_strings(data, width, |part| {
        assert!(part.len() > 0 && part.len() % width == 0);
        assert_eq!(part.as_ptr(), data[at..].as_ptr());
        at += part.len();
        assert!(zero(at / width - 1));
        count += 1;
    });
    assert_eq!(at, data.len());
    assert_eq!(count, 1 + i32::from(zero(0)) + i32::from(zero(1)) + i32::from(zero(2)));
    kani::cover!(bytes[0] == 0 && bytes[1] != 0 && zero(1) && zero(2), "interior zero and empty string");
}

include!("../tests/proofs/mixed.rs");
