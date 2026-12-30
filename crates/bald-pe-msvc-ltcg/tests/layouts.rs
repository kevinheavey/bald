use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64, IMAGE_FILE_MACHINE_I386 as X86,
};
use bald_pe_msvc_ltcg::ipdb::tables;
fn put(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

// Sizes and offsets from a link of 17 modules with 18 function and
// 24 data records. Use the measured offsets independently of the parser.
fn sample(format: u32, minor: u32, starts: [usize; 4]) -> Vec<u8> {
    let mut db = vec![0; starts[3]];
    put(&mut db, 0, 0x7f512e48);
    put(&mut db, 4, format);
    put(&mut db, 12, 19);
    put(&mut db, 16, minor);
    let mut at = if format == 0x41b { 0x2c } else { 0x30 };
    for (start, count) in starts.into_iter().zip([17, 18, 24, 0]) {
        put(&mut db, at, (start - at) as u32);
        put(&mut db, at + 4, count);
        at += 8;
    }
    db
}

#[test]
fn versioned_strides() {
    for (format, minor, offsets, sizes) in [
        (0x41b, 0x69ae0000, [176, 864, 4608, 5664], [40, 208, 44]),
        (0x41f, 29, [176, 1136, 6176, 7232], [56, 280, 44]),
        (0x41f, 44, [176, 1136, 6176, 7232], [56, 280, 44]),
        (0x41f, 50, [176, 1200, 6240, 7296], [60, 280, 44]),
        (0x41f, 51, [176, 1200, 6528, 7680], [60, 296, 48]),
        (0x420, 52, [176, 1200, 7104, 8256], [60, 328, 48]),
        (0x420, 53, [176, 1200, 7104, 8256], [60, 328, 48]),
    ] {
        let db = sample(format, minor, offsets);
        let t = tables(&db, X64).unwrap();
        for ((mut records, size), count) in [t.modules, t.functions, t.data].into_iter().zip(sizes).zip([17, 18, 24]) {
            assert_eq!(records.len(), count);
            assert!(records.all(|record| record.len() == size));
        }
    }
}

#[test]
fn cross_target_layouts() {
    // The module stride changed separately on x86 and ARM64,
    // including a change back to 56 bytes on 19.53 x86.
    for (machine, format, minor, offsets, sizes) in [
        (X86, 0x41f, 29, [176, 1136, 6176, 7232], [56, 280, 44]),
        (X86, 0x41f, 50, [176, 1200, 6240, 7296], [60, 280, 44]),
        (X86, 0x41f, 51, [176, 1136, 6464, 7616], [56, 296, 48]),
        (X86, 0x420, 52, [176, 1200, 7104, 8256], [60, 328, 48]),
        (X86, 0x420, 53, [176, 1136, 7040, 8192], [56, 328, 48]),
        (0xa641, 0x41f, 40, [176, 1136, 6176, 7328], [56, 280, 48]),
        (ARM64, 0x41f, 40, [176, 1136, 6176, 7328], [56, 280, 48]),
        (ARM64, 0x41f, 41, [176, 1200, 6240, 7392], [60, 280, 48]),
        (ARM64, 0x41f, 51, [176, 1264, 6592, 7744], [64, 296, 48]),
        (ARM64, 0x420, 53, [176, 1264, 7168, 8320], [64, 328, 48]),
    ] {
        let db = sample(format, minor, offsets);
        let t = tables(&db, machine).unwrap();
        for (mut records, size) in [t.modules, t.functions, t.data].into_iter().zip(sizes) {
            assert_eq!(records.next().unwrap().len(), size);
        }
    }
}

#[test]
fn reject_unverified_targets_and_inconsistent_tables() {
    let db = sample(0x41f, 50, [176, 1200, 6240, 7296]);
    for machine in [ARM64, 0xa641] {
        assert!(tables(&db, machine).is_err());
    }
    for (at, value) in [(4, 0x420), (16, 51), (16, 54), (0x30, u32::MAX), (0x34, u32::MAX), (0x38, 0)] {
        let mut invalid = db.clone();
        put(&mut invalid, at, value);
        assert!(tables(&invalid, X64).is_err());
    }
    assert!(tables(&db[..db.len() - 1], X64).is_err());
}

#[test]
fn infer_only_unique_known_strides_on_newer_revisions() {
    let mut db = sample(0x420, 54, [176, 1200, 7104, 8256]);
    let t = tables(&db, X64).unwrap();
    assert_eq!([t.modules.len(), t.functions.len(), t.data.len()], [17, 18, 24]);
    for at in [0x34, 0x3c, 0x44] {
        let mut bad = db.clone();
        put(&mut bad, at, 1);
        assert!(tables(&bad, X64).is_err());
    }
    assert!(tables(&db, ARM64).is_err());
    put(&mut db, 4, 0x421);
    assert!(tables(&db, X64).is_err());
    put(&mut db, 4, 0x420);
    put(&mut db, 12, 20);
    assert!(tables(&db, X64).is_err());
}

#[test]
fn historical_ec_record_counts_match_sdk_22000() {
    for minor in [29, 30, 35, 39, 40] {
        let mut db = sample(0x41f, minor, [176, 1136, 6464, 7760]);
        put(&mut db, 0x3c, 19);
        put(&mut db, 0x44, 27);
        let t = tables(&db, 0xa641).unwrap();
        assert_eq!([t.modules.len(), t.functions.len(), t.data.len()], [17, 19, 27]);
    }
}
