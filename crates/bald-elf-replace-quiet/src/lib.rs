//! What an edit that only changes bytes of an object's code and data
//! leaves the same.
//!
//! Most of what a link reads of an object is not those bytes: its section
//! headers, its symbols, its relocation records, its unwind and debug
//! sections' layout, its notes, and the instructions each relocation's
//! value is written into, which a link may rewrite to another form. An edit
//! that leaves all of that as it was (a changed constant, another string of
//! the same length) has a link lay the object out as before, and write
//! other bytes between the fields it relocates: a patch of an object that
//! an earlier patch laid out again writes those bytes where the object is,
//! and nothing else of the image.
//!
//! A re-placing patch copies an object's debug sections too, relocating
//! their fields (`bald_elf_replace_debug::rewrite`), so the same holds of
//! their bytes: at `-g` a changed constant changes `.debug_info`, and the
//! source file's checksum in `.debug_line`, by as many bytes.

use bald_elf_replace_elf::Elf;
use bald_elf_types::{
    Arch, EM_AARCH64, EM_X86_64, SHF_ALLOC, SHF_COMPRESSED, SHF_MERGE, SHF_STRINGS, SHF_TLS, SHT_CREL, SHT_NOBITS,
    SHT_PROGBITS, SHT_REL, SHT_RELA,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RelocationTable {
    Absent,
    One(usize),
    Multiple,
}
impl RelocationTable {
    fn record(&mut self, index: usize) {
        *self = match *self {
            Self::Absent => Self::One(index),
            Self::One(_) | Self::Multiple => Self::Multiple,
        };
    }
}
const _: () = assert!(size_of::<RelocationTable>() <= size_of::<Option<usize>>());

/// An object's [`signature`].
pub struct Signature {
    /// What a quiet edit leaves the same.
    pub hash: u64,
    /// Each section such an edit may change: its index, and the ranges of
    /// it that hold what a link relocates, in order, which stay as the
    /// image has them. A non-allocated one is a debug section
    /// ([`copied_debug`]).
    pub sections: Vec<(usize, Vec<(usize, usize)>)>,
}

/// The names of loaded sections with bytes that a link reads, orders or
/// rebuilds rather than copies.
const READ: [&[u8]; 8] = [
    b".eh_frame",
    b".ctors",
    b".dtors",
    b".init_array",
    b".fini_array",
    b".preinit_array",
    b".sframe",
    b".gnu.warning",
];

/// Whether the non-allocated section `name` of `kind` and `flags` is a debug
/// section a re-placing patch copies and relocates field by field, and no
/// more: not one it merges, compresses or reads (GNU mode keeps the live
/// rows of a `.debug_loc` list that names a dropped section).
pub fn copied_debug(name: &[u8], kind: u32, flags: u64) -> bool {
    kind == SHT_PROGBITS
        && flags & (SHF_ALLOC | SHF_MERGE | SHF_STRINGS | SHF_TLS | SHF_COMPRESSED) == 0
        && matches!(
            name,
            b".debug_info"
                | b".debug_abbrev"
                | b".debug_line"
                | b".debug_ranges"
                | b".debug_rnglists"
                | b".debug_loclists"
                | b".debug_aranges"
                | b".debug_str_offsets"
                | b".debug_addr"
                | b".debug_frame"
                | b".debug_macro"
                | b".debug_macinfo"
        )
}

fn mix(hash: u64, word: u64) -> u64 {
    (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(31)
}

/// The signature of the relocatable object `data`: equal for two objects
/// that differ only in the bytes of loaded code and data outside what
/// their (same) relocations write. None for an object no patch writes
/// that way: one of a machine whose link moves code within a section
/// (RISC-V), or with relocation records in a form but `SHT_RELA`.
pub fn signature(data: &[u8]) -> Option<Signature> {
    let elf = Elf::parse(data)?;
    let arch = match elf.header.machine {
        EM_X86_64 => Arch::X86_64,
        EM_AARCH64 => Arch::Aarch64,
        _ => return None,
    };
    let headers = usize::try_from(bald_elf_replace_elf::u64_at(data, 40)?).ok()?;
    let table = data.get(headers..headers.checked_add(elf.sections.len().checked_mul(64)?)?)?;
    let hashed = bald_input_fingerprint::probe_hash;
    let mut hash = mix(hashed(data.get(..64)?), hashed(table));
    let mut sections = Vec::new();
    // Each section's relocation records, if one table has them: an object
    // of inline functions has thousands of sections, each with its own.
    let mut tables = vec![RelocationTable::Absent; elf.sections.len()];
    for (table, section) in elf.sections.iter().enumerate() {
        if matches!(section.kind, SHT_RELA | SHT_REL | SHT_CREL) {
            tables.get_mut(section.info as usize)?.record(table);
        }
    }
    for (index, section) in elf.sections.iter().enumerate() {
        if section.kind == SHT_NOBITS {
            continue;
        }
        let bytes = elf.bytes(index)?;
        let name = elf.section_name(index).unwrap_or_default();
        let copied = section.kind == SHT_PROGBITS
            && section.flags & SHF_ALLOC != 0
            && section.flags & (SHF_MERGE | SHF_STRINGS | SHF_TLS | SHF_COMPRESSED) == 0
            && !READ.iter().any(|read| name.starts_with(read));
        // A debug section's windows are its relocated fields alone; one
        // whose records this cannot tell is hashed whole, as before.
        let debug = !copied && copied_debug(name, section.kind, section.flags);
        let debug_windows = || match tables[index] {
            RelocationTable::Absent => Some(Vec::new()),
            RelocationTable::One(table) if elf.sections[table].kind == SHT_RELA => {
                bald_input_fingerprint::relocation_windows(arch, elf.bytes(table)?, bytes.len(), false)
            }
            RelocationTable::One(_) | RelocationTable::Multiple => None,
        };
        let windows = if debug {
            match debug_windows() {
                Some(windows) => windows,
                None => {
                    hash = mix(hash, hashed(bytes));
                    continue;
                }
            }
        } else if !copied {
            hash = mix(hash, hashed(bytes));
            continue;
        } else {
            // (The records themselves are a section, and hashed as one.)
            match tables[index] {
                RelocationTable::Absent => Vec::new(),
                RelocationTable::One(table) if elf.sections[table].kind == SHT_RELA => {
                    bald_input_fingerprint::relocation_windows(arch, elf.bytes(table)?, bytes.len(), true)?
                }
                RelocationTable::One(_) | RelocationTable::Multiple => return None,
            }
        };
        hash = mix(hash, windows.len() as u64);
        for &(start, end) in &windows {
            hash = mix(mix(hash, start as u64), hashed(bytes.get(start..end)?));
        }
        sections.push((index, windows));
    }
    Some(Signature { hash: hash.max(1), sections })
}

#[cfg(test)]
mod tests {
    use super::signature;
    use bald_binary_read::endian::{ByteOrder, Le};

    /// A relocatable x86-64 object: `.text` with one `R_X86_64_PC32` at
    /// offset 2, `.comment`, and the tables.
    fn object(text: &[u8; 8], comment: &[u8; 4]) -> Vec<u8> {
        object_with(text, (b".comment", 0x30, comment))
    }

    /// [`object`] with another third section: its name, flags and bytes.
    fn object_with(text: &[u8; 8], (third, flags, bytes): (&[u8], u64, &[u8; 4])) -> Vec<u8> {
        let names = [b"\0.text\0.rela.text\0".as_slice(), third, b"\0.shstrtab\0"].concat();
        let shstrtab = 18 + third.len() as u64 + 1;
        let mut data = vec![0u8; 64];
        data[..8].copy_from_slice(b"\x7fELF\x02\x01\x01\0");
        data[16..20].copy_from_slice(&[1, 0, 0x3e, 0]);
        let mut rela = Vec::new();
        for word in [2u64, 2, 0] {
            rela.extend(word.to_le_bytes());
        }
        let mut headers = vec![[0u64; 8]];
        let mut add = |name: u64, kind: u64, flags: u64, bytes: &[u8], link_info: u64, data: &mut Vec<u8>| {
            headers.push([name | kind << 32, flags, 0, data.len() as u64, bytes.len() as u64, link_info, 1, 0]);
            data.extend_from_slice(bytes);
        };
        add(1, 1, 6, text, 0, &mut data);
        add(7, 4, 0, &rela, 1 << 32, &mut data);
        add(18, 1, flags, bytes, 0, &mut data);
        add(shstrtab, 3, 0, &names, 0, &mut data);
        let at = data.len() as u64;
        Le::put_at::<u64>(&mut data, 40, at);
        data[58..64].copy_from_slice(&[64, 0, 5, 0, 4, 0]);
        for header in headers {
            // (Name and type, and link and info, are half words of one.)
            data.extend(header.iter().flat_map(|word| word.to_le_bytes()));
        }
        data
    }

    #[test]
    fn only_bytes_between_what_a_link_relocates_may_differ() {
        let base = signature(&object(&[1, 2, 0, 0, 0, 0, 7, 8], b"abc\0")).unwrap();
        assert_eq!(base.sections.len(), 1);
        assert_eq!(base.sections[0].0, 1);
        let windows = &base.sections[0].1;
        assert!(windows.iter().any(|&(start, end)| start <= 2 && 6 <= end), "{windows:?}");
        // Bytes outside the relocation's: the same signature.
        let outside = (0..8).find(|at| !windows.iter().any(|&(start, end)| (start..end).contains(at))).unwrap();
        let mut text = [1, 2, 0, 0, 0, 0, 7, 8];
        text[outside] ^= 0x55;
        assert_eq!(signature(&object(&text, b"abc\0")).unwrap().hash, base.hash);
        // Bytes the relocation writes, or of a section a link reads: another.
        assert_ne!(signature(&object(&[1, 2, 9, 0, 0, 0, 7, 8], b"abc\0")).unwrap().hash, base.hash);
        assert_ne!(signature(&object(&[1, 2, 0, 0, 0, 0, 7, 8], b"abd\0")).unwrap().hash, base.hash);
    }

    #[test]
    fn a_debug_section_a_patch_copies_may_differ_where_nothing_relocates_it() {
        let text = [1, 2, 0, 0, 0, 0, 7, 8];
        let base = signature(&object_with(&text, (b".debug_info", 0, b"abcd"))).unwrap();
        assert_eq!(base.sections.iter().map(|(index, _)| *index).collect::<Vec<_>>(), [1, 3]);
        let other = signature(&object_with(&text, (b".debug_info", 0, b"abzd"))).unwrap();
        assert_eq!(other.hash, base.hash);
        // One a patch merges, or reads, is hashed whole.
        let merged = |bytes| signature(&object_with(&text, (b".debug_str", 0x30, bytes))).unwrap();
        assert_ne!(merged(b"abcd").hash, merged(b"abzd").hash);
        let loc = |bytes| signature(&object_with(&text, (b".debug_loc", 0, bytes))).unwrap();
        assert_ne!(loc(b"abcd").hash, loc(b"abzd").hash);
    }
}

#[test]
fn duplicate_tables_never_recover_uniqueness() {
    let mut table = RelocationTable::Absent;
    table.record(0);
    assert_eq!(table, RelocationTable::One(0));
    table.record(1);
    table.record(2);
    assert_eq!(table, RelocationTable::Multiple);
}
