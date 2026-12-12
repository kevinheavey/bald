#[kani::proof]
#[kani::unwind(9)]
fn word_matches_scalar_boundaries() {
    let word: [u8; 8] = kani::any();
    let pending = usize::from(kani::any::<u8>() % 10);
    let (mut count, mut width) = (0, pending);
    let mut valid = true;
    for byte in word {
        width += 1;
        if width == 10 && byte != 0 && byte != 127 {
            valid = false;
        }
        if byte < 128 {
            width = 0;
            count += 1;
        }
    }
    assert_eq!(super::scan_word(word, pending), valid.then_some((count, width)));
    kani::cover!(valid && pending == 9 && word[0] == 127, "ten byte negative");
    kani::cover!(count == 0 && valid && pending == 1, "nine incomplete bytes");
    kani::cover!(!valid && count != 0, "invalid crossing field");
}
fn check<const W: usize, const RELA: bool>() {
    let n = if RELA { 3 } else { 2 };
    let mut raw = [0u8; 48];
    let input: [u64; 6] = kani::any();
    let mut expected = [0i64; 6];
    for i in 0..2 * n {
        raw[i * W..(i + 1) * W].copy_from_slice(&input[i].to_le_bytes()[..W]);
        expected[i] = if W == 8 {
            input[i] as i64
        } else if i % n == 2 {
            i64::from(input[i] as i32)
        } else {
            i64::from(input[i] as u32)
        };
    }
    let mut v = [0i64; 10];
    let mut at = 0;
    super::fields(&raw[..2 * n * W], super::Format { wide: W == 8, rela: RELA }, |x| {
        v[at] = x;
        at += 1;
    });
    assert_eq!(at, 4 + 2 * n);
    assert_eq!((v[0], v[1], v[2], v[3]), (2, 0, 2, if RELA { 8 } else { 0 }));
    let mut last = [0i64; 3];
    for i in 0..2 * n {
        let j = i % n;
        let delta = v[4 + i];
        last[j] = if j == 1 { delta } else { last[j].wrapping_add(delta) };
        assert_eq!(last[j], expected[i]);
    }
    kani::cover!(
        input[0] > input[n] && expected[2] != 0 && expected[5] == 0 || (!RELA && input[0] > input[n]),
        "descending with reset"
    );
}
#[kani::proof]
#[kani::unwind(7)]
fn rel32() {
    check::<4, false>();
}
#[kani::proof]
#[kani::unwind(7)]
fn rel64() {
    check::<8, false>();
}
#[kani::proof]
#[kani::unwind(7)]
fn rela32() {
    check::<4, true>();
}
#[kani::proof]
#[kani::unwind(7)]
fn rela64() {
    check::<8, true>();
}
#[kani::proof]
#[kani::unwind(2)]
fn short_encoded_group() {
    let (a, b, c) = (kani::any::<u8>() & 63, kani::any::<u8>() & 63, kani::any::<u8>() & 63);
    let raw = [a, 0, 0, 0, b, 0, 0, 0, c, 0, 0, 0];
    let mut bytes = Vec::with_capacity(7);
    super::fields(&raw, super::Format { wide: false, rela: true }, |x| super::sleb(&mut bytes, x));
    assert_eq!(bytes.len(), 7);
    assert_eq!((bytes[0], bytes[1], bytes[2], bytes[3]), (1, 0, 1, 8));
    assert_eq!((bytes[4], bytes[5], bytes[6]), (a, b, c));
}
