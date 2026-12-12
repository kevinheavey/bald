#![cfg(kani)]
#![allow(dead_code, reason = "exercise the private page writer")]
use bald_macho_incr_tables::relocate;
mod page {
    include!("../src/fixups.rs");
    #[kani::proof]
    #[kani::unwind(4)]
    fn removal_and_insertion_preserve_payloads_and_reach_every_successor() {
        let arm: bool = kani::any();
        let stride = if arm { 8 } else { 4 };
        let max = if arm { 2047 } else { 4095 };
        let [a, b, c]: [u16; 3] = kani::any();
        kani::assume(a < b && b < c && c < 32768);
        let [a, b, c] = [a, b, c].map(u64::from);
        let (freed, insert): (bool, bool) = kani::any();
        let keep = !freed || insert;
        let offsets = if keep { [a, b, c] } else { [a, c, 0] };
        let keys = &offsets[..if keep { 3 } else { 2 }];
        let [one, two, three, new]: [u64; 4] = kani::any();
        let mask = max << 51;
        let mut n = 0;
        let result = relink(
            keys,
            arm,
            |at| {
                let original = if at == a {
                    one
                } else if at == c {
                    three
                } else if insert {
                    new
                } else {
                    two
                };
                split_link(original, arm).0
            },
            |at, word| {
                assert_eq!(at, keys[n]);
                let expected = if n == 0 {
                    one
                } else if n + 1 == keys.len() {
                    three
                } else if insert {
                    new
                } else {
                    two
                };
                assert_eq!(word & !mask, expected & !mask);
                let jump = (word & mask) >> 51;
                if n + 1 == keys.len() {
                    assert_eq!(jump, 0);
                } else if keys[n + 1] % stride == 0 {
                    assert_eq!(at + jump * stride, keys[n + 1]);
                }
                n += 1;
                Some(())
            },
        );
        let fits = |x, y| y % stride == 0 && y - x <= max * stride;
        let valid = a % stride == 0 && if keep { fits(a, b) && fits(b, c) } else { fits(a, c) };
        assert_eq!(result.is_ok(), valid);
        if valid {
            assert_eq!(result.unwrap(), a as u16);
            assert_eq!(n, keys.len());
        }
        kani::cover!(valid && insert && freed, "new payload replaces freed pointer");
        kani::cover!(
            !keep && !valid && fits(a, b) && fits(b, c) && a % stride == 0,
            "deleting the middle pointer breaks reach"
        );
    }
}
