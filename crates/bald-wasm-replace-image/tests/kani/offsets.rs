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

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn every_wasm32_address_has_a_minimal_signed_offset_expression() {
    let bits: u32 = kani::any();
    let length = match bits as i32 {
        -64..=63 => 1,
        -8192..=8191 => 2,
        -1_048_576..=1_048_575 => 3,
        -134_217_728..=134_217_727 => 4,
        _ => 5,
    };
    let mut bytes = Vec::with_capacity(7);
    bytes.push(0x41);
    I32Const::address(u64::from(bits)).write_leb(&mut bytes);
    assert_eq!(bytes.len(), length + 1);
    assert_eq!(bytes[length] & 0xc0, if bits < 0x8000_0000 { 0 } else { 0x40 });
    assert!(I32Const::read(&bytes, &mut 0).is_none());
    bytes.push(0x0b);
    let mut at = 0;
    assert_eq!(I32Const::read(&bytes, &mut at).unwrap().bits(), bits);
    assert_eq!(at, bytes.len());
    kani::cover!(bits == 0x7fff_ffff, "last low address");
    kani::cover!(bits == 0x8000_0000, "first high address");
    kani::cover!(bits == u32::MAX && length == 1, "one-byte negative offset");
}
