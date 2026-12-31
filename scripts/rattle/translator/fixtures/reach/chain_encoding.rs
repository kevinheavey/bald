//! Check both chained fixup formats, including a promoted constant and
//! extraction of each permitted stride with unrelated payload bits set.
use bald_macho_chain_encoding::{Stride, join_link, next_max, split_link};

const STOP: Stride<false> = Stride::END;
const ZERO: u64 = join_link(0, Stride::<true>::END);
const PAYLOAD: u64 = 0x8004_1234_5678_9abc;

fn main() {
    let end: &'static Stride<true> = &Stride::END;
    assert_eq!(join_link(PAYLOAD, STOP), PAYLOAD);
    assert_eq!(join_link(PAYLOAD, *end), PAYLOAD);
    assert_eq!(ZERO, 0);
    assert_eq!(next_max(false), 4095);
    assert_eq!(next_max(true), 2047);
    assert!(Stride::<false>::checked(4096).is_none());
    assert!(Stride::<true>::checked(2048).is_none());
    let mut count = 0;
    for n in 0..4096 {
        let word = join_link(PAYLOAD, Stride::<false>::checked(n).unwrap());
        assert_eq!(word, PAYLOAD | n << 51);
        let (payload, stride) = split_link(word, false);
        assert_eq!(payload, PAYLOAD);
        assert_eq!(stride, n);
        count += 1;
    }
    for n in 0..2048 {
        let base = PAYLOAD | 1 << 62;
        let word = join_link(base, Stride::<true>::checked(n).unwrap());
        assert_eq!(word, base | n << 51);
        let (payload, stride) = split_link(word, true);
        assert_eq!(payload, base);
        assert_eq!(stride, n);
        count += 1;
    }
    println!("chained strides={}", count);
}
