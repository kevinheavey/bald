use super::I32Const;

#[test]
fn segment_immediates_use_signed_leb_for_both_halves_of_memory() {
    for (bits, encoding) in [
        (0, &[0][..]),
        (63, &[63]),
        (64, &[0xc0, 0]),
        (0x7fff_ffff, &[0xff, 0xff, 0xff, 0xff, 7]),
        (0x8000_0000, &[0x80, 0x80, 0x80, 0x80, 0x78]),
        (0xffff_ffff, &[0x7f]),
    ] {
        let mut bytes = vec![0x41];
        I32Const::address(bits).write_leb(&mut bytes);
        assert_eq!(&bytes[1..], encoding);
        bytes.push(0x0b);
        let mut at = 0;
        assert_eq!(u64::from(I32Const::read(&bytes, &mut at).unwrap().bits()), bits);
        assert_eq!(at, bytes.len());
        assert!(I32Const::read(&bytes[..bytes.len() - 1], &mut 0).is_none());
    }
}
