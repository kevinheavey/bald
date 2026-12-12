#[allow(dead_code, reason = "referenced by kani::stub")]
fn diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[kani::proof]
#[kani::unwind(7)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn heap_operand_obeys_signed_width_and_byte_limit() {
    let input: [u8; 7] = kani::any();
    let n = kani::any_where(|n: &usize| *n <= 6);
    let mut reader = super::Reader { bytes: &input[..n + 1], pos: 1 };
    let result = reader.i33();
    let mut expected = None;
    let mut used = 0;
    let mut value = 0i64;
    for i in 0..n.min(5) {
        let digit = input[i + 1];
        value += i64::from(digit % 128) << (7 * i);
        used += 1;
        if digit < 128 {
            if digit >= 64 {
                value -= 1i64 << (7 * used);
            }
            if (-4294967296..4294967296).contains(&value) {
                expected = Some(value);
            }
            break;
        }
    }
    assert!(reader.pos == used + 1);
    assert!(result.as_ref().ok().copied() == expected);
    kani::cover!(expected == Some(-4294967296), "signed minimum");
    kani::cover!(expected == Some(4294967295), "largest unsigned type index");
    kani::cover!(used == 5 && n == 6 && input[5] >= 128 && input[6] == 0, "sixth byte ignored");
    kani::cover!(used == 4 && n == 4 && input[4] >= 128, "truncated");
    std::mem::forget(result);
}
