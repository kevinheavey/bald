#![cfg(kani)]

#[kani::proof]
#[kani::unwind(5)]
fn every_encoded_non_utf8_single_byte_path_decodes_to_its_original_byte() {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let value = kani::any::<u8>() | 0x80;
    let name = [0, HEX[usize::from(value >> 4)], HEX[usize::from(value & 15)]];
    let name = std::str::from_utf8(&name).unwrap();
    let decoded = bald_input_file_name::decode(name);
    assert!(decoded.as_ref() == [value]);
    kani::cover!(value == 0x80);
    kani::cover!(value == 0xbf);
}
