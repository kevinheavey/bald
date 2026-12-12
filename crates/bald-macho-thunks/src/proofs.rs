use super::{EncodingError, encode};

#[kani::proof]
#[kani::unwind(4)]
fn arm64_thunk_decodes_to_exact_target() {
    let (at, target): (u64, u64) = kani::any();
    let distance = i128::from(target) - i128::from(at);
    let page_delta = i128::from(target / 4096) - i128::from(at / 4096);
    let near = (-134217728..134217728).contains(&distance);
    let aligned = at % 4 == 0 && target % 4 == 0;
    let far_ok = (-1048576..1048576).contains(&page_delta);
    let result = encode(at, target);
    assert_eq!(result.is_ok(), aligned && (near || far_ok));
    assert_eq!(matches!(result, Err(EncodingError::Alignment)), !aligned);
    if let Ok(bytes) = result {
        let word = |i: usize| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
        let op = word(0);
        let actual = if near {
            assert_eq!(op >> 26, 5);
            i128::from(at) + i128::from(((op << 6) as i32) >> 6) * 4
        } else {
            assert_eq!(op & 0x9f00001f, 0x90000010);
            assert_eq!(word(4) & 0xffc003ff, 0x91000210);
            assert_eq!(word(8), 0xd61f0200);
            let imm = ((op >> 5 & 0x7ffff) << 2) | (op >> 29 & 3);
            let pages = ((imm << 11) as i32) >> 11;
            (i128::from(at / 4096) + i128::from(pages)) * 4096 + i128::from(word(4) >> 10 & 4095)
        };
        assert_eq!(actual, i128::from(target));
        kani::cover!(distance == 134217728, "first forward long branch");
        kani::cover!(page_delta == -1048576, "last backward page");
    }
}
