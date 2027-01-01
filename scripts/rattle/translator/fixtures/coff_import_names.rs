//! Short import members borrow their symbol and DLL bytes from the archive.
//! Verify the owned result after the temporary member has gone away.
use bald_coff_archive::{is_short_import, parse_short_import};

fn member(machine: u16, field: u16, word: u16, symbols: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; 20];
    bytes[2..4].copy_from_slice(&0xffff_u16.to_le_bytes());
    bytes[6..8].copy_from_slice(&machine.to_le_bytes());
    bytes[12..16].copy_from_slice(&(symbols.len() as u32).to_le_bytes());
    bytes[16..18].copy_from_slice(&word.to_le_bytes());
    bytes[18..20].copy_from_slice(&field.to_le_bytes());
    bytes.extend_from_slice(symbols);
    bytes
}

fn check(bytes: Vec<u8>) {
    let candidate = is_short_import(&bytes);
    let result = parse_short_import(&bytes);
    drop(bytes);
    match result {
        Ok(value) => {
            assert!(candidate);
            println!(
                "import {} {} {} {:?} {} {:?} {:?} {:?}",
                value.machine,
                value.import_type,
                value.identity_name_type(),
                value.ordinal(),
                value.ordinal_or_hint,
                value.name,
                value.dll,
                value.import_name
            );
        }
        Err(error) => println!("bad {} {:?}", candidate, error.to_string()),
    }
}

fn main() {
    for machine in [0x14c, 0x8664, 0xaa64, 0xa641, 0xa64e, 0] {
        for field in 0..=32 {
            for &symbols in &[
                b"_entry@8\0DLL.dll\0".as_slice(),
                b"@fast@0\0x\0real\0",
                b"?fn@@$$hYAHH@Z\0lib\0s\0",
                b"#function\0Other.DLL\0\xffapi\0",
                b"\xff@x\0\x80\0\x81\0",
                b"_\0d\0\0",
                b"plain\0\0",
                b"\0lib\0",
                b"missing",
            ] {
                check(member(machine, field, u16::MAX, symbols));
            }
        }
    }
    for byte in 0..=255u8 {
        let symbols = [b'_', byte, b'@', b'1', 0, b'a', byte, 0];
        check(member(0x8664, 12, u16::from(byte), &symbols));
    }
    let valid = member(0x8664, 16, 0, b"symbol\0dll\0export\0");
    for end in 0..=valid.len() {
        check(valid[..end].to_vec());
    }
    for index in 0..valid.len() {
        let mut changed = valid.clone();
        changed[index] ^= 0xff;
        check(changed);
    }
}
