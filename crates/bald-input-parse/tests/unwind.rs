mod support;

use bald_elf_types::{EM_AARCH64, EM_X86_64, R_AARCH64_PREL32, R_X86_64_PC32};
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use support::{put16, put32, put64};

const FRAME: usize = 64 + 6 * 64;
const RELA: usize = FRAME + 24 + 16 * 24;
const SYMS: usize = RELA + 16 * 24;

/// A CIE followed by sixteen FDEs pointing to one local section. Duplicate
/// targets are legal here even though ICF needs a more general index.
fn object(machine: u16, kind: u32) -> Vec<u8> {
    let names = b"\0.eh_frame\0.text\0";
    let strings = SYMS + 48;
    let mut b = vec![0; strings + names.len()];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put16(&mut b, 16, 1);
    put16(&mut b, 18, machine);
    put32(&mut b, 20, 1);
    put64(&mut b, 40, 64);
    put16(&mut b, 52, 64);
    put16(&mut b, 58, 64);
    put16(&mut b, 60, 6);
    put16(&mut b, 62, 5);
    let mut header = |i: usize, name, ty, flags, offset, size, link, info, stride| {
        let at = 64 + 64 * i;
        put32(&mut b, at, name);
        put32(&mut b, at + 4, ty);
        put64(&mut b, at + 8, flags);
        put64(&mut b, at + 24, offset as u64);
        put64(&mut b, at + 32, size as u64);
        put32(&mut b, at + 40, link);
        put32(&mut b, at + 44, info);
        put64(&mut b, at + 56, stride);
    };
    header(1, 11, 1, 6, 0, 4, 0, 0, 0);
    header(2, 1, 1, 2, FRAME, RELA - FRAME, 0, 0, 0);
    header(3, 0, 4, 0, RELA, SYMS - RELA, 4, 2, 24);
    header(4, 0, 2, 0, SYMS, 48, 5, 2, 24);
    header(5, 0, 3, 0, strings, names.len(), 0, 0, 0);
    b[strings..].copy_from_slice(names);
    b[SYMS + 28] = 3;
    put16(&mut b, SYMS + 30, 1);
    put32(&mut b, FRAME, 20);
    b[FRAME + 8..FRAME + 17].copy_from_slice(&[1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b]);
    for i in 0..16 {
        let start = 24 * (i + 1);
        put32(&mut b, FRAME + start, 20);
        put32(&mut b, FRAME + start + 4, (start + 4) as u32);
        put32(&mut b, FRAME + start + 12, 4);
        put64(&mut b, RELA + i * 24, (start + 8) as u64);
        put64(&mut b, RELA + i * 24 + 8, (1 << 32) | u64::from(kind));
    }
    b
}

fn storage() -> LinkStorage {
    let s = LinkStorage::new();
    s.validate_lld_inputs(true);
    s.set_section_policy(true, false);
    s
}

#[test]
fn cached_frames_require_the_same_inputs() {
    for (machine, kind) in [(EM_X86_64, R_X86_64_PC32), (EM_AARCH64, R_AARCH64_PREL32)] {
        let bytes = object(machine, kind);
        let s = storage();
        let obj = bald_test_support_par::par(|par| parse_object(par, &s, "frame.o", &bytes)).unwrap();
        assert!(obj.relas.deferred_checks());
        let data = obj.section_bytes(2).unwrap();
        let table = &obj.relas_for(2).unwrap();
        let run = obj.frame_run(2, data, table).unwrap();
        assert_eq!(run.cie, 24);
        assert_eq!(run.rows.len(), 16);
        assert_eq!(run.rows[15], (1, 408));
        assert_eq!(run.bounds, (1, 392));
        assert!(obj.frame_run(1, data, table).is_none());
        assert!(obj.frame_run(2, &data[..24], table).is_none());
        assert!(obj.frame_run(2, data, &obj.relas_for(1).unwrap()).is_none());
        let old = obj.symbols;
        obj.symbols = s.copy_slice(old);
        assert!(obj.frame_run(2, data, table).is_none());
        obj.symbols = old;
        obj.first_global = 1;
        assert!(obj.frame_run(2, data, table).is_none());
        assert!(!run.all_local(2, table, obj.first_global));
    }
}

#[test]
fn one_unsuitable_record_falls_back_for_the_whole_section() {
    let last = FRAME + 16 * 24;
    for offset in [FRAME + 16, last + 4, last + 12, RELA + 15 * 24, RELA + 15 * 24 + 8, RELA + 15 * 24 + 16] {
        let mut bytes = object(EM_X86_64, R_X86_64_PC32);
        bytes[offset] ^= if offset == last + 12 { 4 } else { 1 };
        let s = storage();
        let obj = bald_test_support_par::par(|par| parse_object(par, &s, "frame.o", &bytes)).unwrap();
        assert!(obj.local_frames.is_none(), "altered byte {offset}");
    }
}
