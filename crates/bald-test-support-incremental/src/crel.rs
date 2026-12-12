//! Objects whose relocation tables are in LLVM's compact encoding.

use bald_binary_read::endian::{ByteOrder, Le};
use std::path::Path;

const SHT_RELA: u32 = 4;
const SHT_CREL: u32 = 0x4000_0014;

pub fn uleb(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        out.push(byte | u8::from(value != 0) << 7);
        if value == 0 {
            break;
        }
    }
}

pub fn sleb(mut value: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let done = value == 0 && byte & 0x40 == 0 || value == -1 && byte & 0x40 != 0;
        out.push(byte | u8::from(!done) << 7);
        if done {
            break;
        }
    }
}

/// Rewrite every `SHT_RELA` table of the ELF64 little-endian object at
/// `path` as an `SHT_CREL` table with explicit addends, as
/// `clang -Wa,--crel` writes them, in place.
pub fn rela_to_crel(path: &Path) {
    rewrite_rela(path, Encoding::InPlace);
}

/// Append new CREL sections, leaving the old RELA bytes untouched. Explicitly
/// encode every field, including zero deltas, for debug and runtime fixtures
/// on hosts whose assemblers cannot produce CREL.
pub fn append_crel(path: &Path) {
    rewrite_rela(path, Encoding::AllFields);
}

/// Rewrite every SHT_RELA table of the object at `path` as SHT_CREL, the
/// way LLVM 19's `--crel` emits it (explicit addends, unscaled offsets).
/// The CREL bytes go at the end of the file; the old tables become dead.
pub fn append_compact_crel(path: &Path) {
    rewrite_rela(path, Encoding::AppendCompact);
}

enum Encoding {
    InPlace,
    AppendCompact,
    AllFields,
}

fn rewrite_rela(path: &Path, encoding: Encoding) {
    // The appended LLVM-style fixture uses signed 32-bit deltas for
    // symbol indices and relocation types, which are both ELF words.
    let field_delta = |new: u64, old: u64| {
        let delta = new as i64 - old as i64;
        match encoding {
            Encoding::AppendCompact => i64::from(delta as i32),
            Encoding::AllFields | Encoding::InPlace => delta,
        }
    };
    let mut data = std::fs::read(path).unwrap();
    let u16_at = |d: &[u8], at: usize| Le::get_at::<u16>(d, at);
    let u32_at = |d: &[u8], at: usize| Le::get_at::<u32>(d, at);
    let u64_at = |d: &[u8], at: usize| Le::get_at::<u64>(d, at);
    let shoff = u64_at(&data, 0x28) as usize;
    for index in 0..usize::from(u16_at(&data, 0x3c)) {
        let header = shoff + index * 64;
        if u32_at(&data, header + 4) != SHT_RELA {
            continue;
        }
        let (offset, size) = (u64_at(&data, header + 24) as usize, u64_at(&data, header + 32) as usize);
        let count = size / 24;
        let mut encoded = Vec::new();
        uleb((count as u64) << 3 | 4, &mut encoded);
        let (mut at, mut symbol, mut kind, mut addend) = (0u64, 0u64, 0u64, 0i64);
        for entry in 0..count {
            let base = offset + entry * 24;
            let (r_offset, info) = (u64_at(&data, base), u64_at(&data, base + 8));
            let r_addend = u64_at(&data, base + 16) as i64;
            let (sym, ty) = (info >> 32, info & 0xffff_ffff);
            let (delta, flags) = match encoding {
                Encoding::InPlace | Encoding::AppendCompact => {
                    let flags = u8::from(sym != symbol) | u8::from(ty != kind) << 1 | u8::from(r_addend != addend) << 2;
                    (r_offset - at, flags)
                }
                Encoding::AllFields => (r_offset.wrapping_sub(at), 7),
            };
            at = r_offset;
            let first = (delta << 3) as u8 & 0x78 | flags;
            if delta < 0x10 {
                encoded.push(first);
            } else {
                encoded.push(first | 0x80);
                uleb(delta >> 4, &mut encoded);
            }
            if flags & 1 != 0 {
                sleb(field_delta(sym, symbol), &mut encoded);
                symbol = sym;
            }
            if flags & 2 != 0 {
                sleb(field_delta(ty, kind), &mut encoded);
                kind = ty;
            }
            if flags & 4 != 0 {
                sleb(r_addend.wrapping_sub(addend), &mut encoded);
                addend = r_addend;
            }
        }
        match encoding {
            Encoding::InPlace => {
                assert!(encoded.len() <= size);
                data[offset..offset + encoded.len()].copy_from_slice(&encoded);
            }
            Encoding::AllFields | Encoding::AppendCompact => {
                let start = data.len() as u64;
                data.extend_from_slice(&encoded);
                Le::put_at(&mut data, header + 24, start);
            }
        }
        Le::put_at::<u32>(&mut data, header + 4, SHT_CREL);
        Le::put_at(&mut data, header + 32, encoded.len() as u64);
        if !matches!(encoding, Encoding::AppendCompact) {
            Le::put_at(&mut data, header + 48, 1u64);
        }
        Le::put_at(&mut data, header + 56, 1u64);
    }
    std::fs::write(path, data).unwrap();
}

/// Append compact tables for fixtures with one zero-addend relocation per
/// section. The old RELA bytes remain in place for fingerprint comparisons.
#[track_caller]
pub fn compact_single_relocations(bytes: &mut Vec<u8>, explicit_addend: bool) {
    let view = bald_elf64_view::Elf64View::parse(bytes).unwrap();
    let headers = view.section_table_bytes().as_ptr() as usize - bytes.as_ptr() as usize;
    let mut edits = Vec::new();
    for i in 0..view.section_count() {
        let section = view.section(i).unwrap();
        if section.section_type() != SHT_RELA {
            continue;
        }
        let record = &bytes[section.file_range(bytes.len()).unwrap()];
        assert_eq!(record.len(), 24);
        assert_eq!(&record[16..], &[0; 8]);
        let offset = Le::get_at::<u64>(record, 0);
        let info = Le::get_at::<u64>(record, 8);
        let (header, shift) = if explicit_addend {
            (12, 3) // one record, explicit zero addend
        } else {
            (8, 2) // one relocation, no explicit addends
        };
        let mut encoded = vec![header];
        uleb((offset << shift) | 3, &mut encoded);
        sleb((info >> 32) as i64, &mut encoded);
        sleb((info & 0xffff_ffff) as i64, &mut encoded);
        edits.push((headers + i * 64, encoded));
    }
    for (header, encoded) in edits {
        let offset = bytes.len();
        bytes.extend_from_slice(&encoded);
        Le::put_at(bytes, header + 4, SHT_CREL);
        Le::put_at(bytes, header + 24, offset as u64);
        Le::put_at(bytes, header + 32, encoded.len() as u64);
        Le::put_at(bytes, header + 56, 1u64);
    }
}
