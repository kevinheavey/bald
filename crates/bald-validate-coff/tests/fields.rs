//! Tiny direct COFF object, independent of installed compiler tools.
use bald_validate_coff::{Id, Inputs};
use std::collections::BTreeMap;

fn object(fields: &[(u32, u16)]) -> Vec<u8> {
    let mut raw = vec![0; 76];
    raw[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
    raw[8..12].copy_from_slice(&(76 + 10 * fields.len() as u32).to_le_bytes());
    raw[12] = 1;
    raw[20..25].copy_from_slice(b".text");
    raw[36] = 16;
    raw[40] = 60;
    raw[44] = 76;
    raw[52] = fields.len() as u8;
    raw[56..60].copy_from_slice(&0x60500020u32.to_le_bytes());
    raw[60] = 0x56;
    for &(offset, kind) in fields {
        raw.extend(offset.to_le_bytes());
        raw.extend([0; 4]);
        raw.extend(kind.to_le_bytes());
    }
    raw.extend(*b"start\0\0\0");
    raw.extend([0, 0, 0, 0, 1, 0, 0x20, 0, 2, 0]);
    raw.extend(4u32.to_le_bytes());
    raw
}

#[test]
fn every_truncated_record_and_bad_field_fails_closed() {
    let valid = object(&[(1, 4)]);
    for len in 0..valid.len() {
        assert!(Inputs::parse(&[valid[..len].to_vec()]).is_err(), "accepted prefix {len}");
    }
    for fields in [&[(9, 1)][..], &[(1, 1), (8, 4)], &[(1, 4), (1, 4)], &[(1, 2)], &[(1, 10)]] {
        assert!(Inputs::parse(&[object(fields)]).is_err());
    }
    let mut bad = valid;
    bad[80] = 1; // one past the last symbol
    assert!(Inputs::parse(&[bad]).is_err());
}

#[test]
fn signed_addends_and_rel32_trailing_bytes() {
    for trailing in 0..=5 {
        let mut raw = object(&[(1, 4 + trailing)]);
        raw[61..65].copy_from_slice(&(-3i32).to_le_bytes());
        let data = [raw];
        let inputs = Inputs::parse(&data).unwrap();
        let placements = BTreeMap::from([(Id(0, 1), 0x2000)]);
        let definitions = inputs.definitions(&placements).unwrap();
        let expected = u64::from((-8 - i32::from(trailing)) as u32);
        let check = |value| {
            inputs.check_fields(0x140000000, &placements, &definitions, |at, n| {
                assert_eq!((at, n), (0x2001, 4));
                Ok(value)
            })
        };
        assert!(check(expected).unwrap().is_empty());
        assert!(check(expected + 1).is_err());
        let mut bytes = data[0][60..76].to_vec();
        bytes[1..5].fill(0xab);
        let part = &inputs.parts[0];
        part.check_literals(&bytes).unwrap();
        bytes[5] = 1;
        assert!(part.check_literals(&bytes).is_err());
    }
}

#[test]
fn va_and_rva_have_distinct_base_and_loader_obligations() {
    let mut raw = object(&[(0, 1), (8, 3)]);
    raw[60..68].copy_from_slice(&(-8i64).to_le_bytes());
    raw[68] = 5;
    let data = [raw];
    let inputs = Inputs::parse(&data).unwrap();
    assert_eq!(inputs.parts[0].anchor(0xcc), None);
    let placements = BTreeMap::from([(Id(0, 1), 0x2000)]);
    let definitions = inputs.definitions(&placements).unwrap();
    let sites = inputs
        .check_fields(0x140000000, &placements, &definitions, |at, n| match (at, n) {
            (0x2000, 8) => Ok(0x140001ff8),
            (0x2008, 4) => Ok(0x2005),
            _ => panic!("wrong site"),
        })
        .unwrap();
    assert_eq!(sites, BTreeMap::from([(0x2000, 0x1ff8)]));
}

fn needs_pdb(data: &[u8], name: &[u8; 8]) -> bool {
    // Add one discardable debug section before the text and symbol data.
    let mut raw = object(&[]);
    raw[2] = 2;
    raw[8] += 40;
    raw[40] += 40;
    raw[44] += 40;
    let mut debug = [0; 40];
    debug[..8].copy_from_slice(name);
    debug[16..20].copy_from_slice(&(data.len() as u32).to_le_bytes());
    debug[20..24].copy_from_slice(&(raw.len() as u32 + 40).to_le_bytes());
    debug[36..].copy_from_slice(&0x42300040u32.to_le_bytes());
    raw.splice(60..60, debug);
    raw.extend(data);
    Inputs::parse(&[raw]).unwrap().codeview
}

#[test]
fn only_complete_identity_records_can_omit_the_pdb() {
    // C13, symbols, empty S_OBJNAME, S_COMPILE3 with an x64 version string.
    let mut data = vec![4, 0, 0, 0, 0xf1, 0, 0, 0, 44, 0, 0, 0, 10, 0, 1, 0x11];
    data.extend([0; 8]);
    data.extend([30, 0, 0x3c, 0x11, 0, 0, 0, 0, 0xd0, 0]);
    data.extend([0; 16]);
    data.extend(b"clang\0");
    assert!(!needs_pdb(&data, b".debug$S"));
    assert!(needs_pdb(&data, b".debug$T"));
    for end in 0..data.len() {
        assert!(needs_pdb(&data[..end], b".debug$S"));
    }
    for offset in [0, 4, 8, 12, 14, 24, 26, 32, 55] {
        data[offset] ^= 1;
        assert!(needs_pdb(&data, b".debug$S"), "offset {offset}");
        data[offset] ^= 1;
    }
    data.extend([2, 0, 6, 0]); // S_END, even with the updated subsection size
    data[8] += 4;
    assert!(needs_pdb(&data, b".debug$S"));
}
