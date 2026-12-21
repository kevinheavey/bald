//! `LC_DYLD_CHAINED_FIXUPS`: every import, in any of the three import
//! formats, and every pointer each page's chain holds, in the 64-bit and
//! arm64e pointer formats, with arm64e signing fields.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::{c_str, load_commands, segments};

const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
const PAGE_NONE: u16 = 0xffff;

/// One import. `ordinal` is signed: -1 the main executable, -2 flat
/// lookup, -3 weak lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub name: String,
    pub ordinal: i32,
    pub weak: bool,
    pub addend: i64,
}

/// An arm64e pointer's signing: key 0-3 is IA, IB, DA, DB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Auth {
    pub key: u8,
    pub diversity: u16,
    pub address_diversity: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pointer {
    /// `target` is an offset from the image's `__TEXT` start, whatever the
    /// format stores; `high8` is the top byte dyld restores.
    Rebase {
        target: u64,
        high8: u8,
        auth: Option<Auth>,
    },
    Bind {
        import: u32,
        addend: i64,
        auth: Option<Auth>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fixups {
    /// 1 `DYLD_CHAINED_IMPORT`, 2 `_ADDEND`, 3 `_ADDEND64`.
    pub import_format: u32,
    pub imports: Vec<Import>,
    /// Each segment's pointer format, by segment index.
    pub formats: Vec<Option<u16>>,
    /// Each pointer's address and contents, in chain order per page.
    pub pointers: Vec<(u64, Pointer)>,
}

fn bits(value: u64, low: u32, width: u32) -> u64 {
    (value >> low) & ((1 << width) - 1)
}

fn signed_ordinal(raw: u64, width: u32) -> i32 {
    // The special ordinals are the top values of the field.
    if raw >= (1 << width) - 15 { raw as i32 - (1 << width) } else { raw as i32 }
}

/// The image's chained fixups, or `None` when it has none.
pub fn fixups(image: &[u8]) -> Option<Fixups> {
    let command = load_commands(image).into_iter().find(|command| command.cmd == LC_DYLD_CHAINED_FIXUPS)?;
    let blob = &image[Le::get_at::<u32>(image, command.offset + 8) as usize..];
    let word = |at: usize| Le::get_at::<u32>(blob, at);
    let (starts, table, symbols, count, import_format) =
        (word(4) as usize, word(8) as usize, word(12) as usize, word(16) as usize, word(20));
    let imports = (0..count)
        .map(|i| {
            let (ordinal, weak, name, addend) = match import_format {
                1 | 2 => {
                    let record = u64::from(word(table + i * (4 * import_format as usize)));
                    let addend = if import_format == 2 { i64::from(word(table + i * 8 + 4) as i32) } else { 0 };
                    (signed_ordinal(bits(record, 0, 8), 8), bits(record, 8, 1), bits(record, 9, 23), addend)
                }
                3 => {
                    let record = Le::get_at::<u64>(blob, table + i * 16);
                    let addend = Le::get_at::<u64>(blob, table + i * 16 + 8) as i64;
                    (signed_ordinal(bits(record, 0, 16), 16), bits(record, 16, 1), bits(record, 32, 32), addend)
                }
                format => panic!("chained import format {format}"),
            };
            Import { name: c_str(blob, symbols + name as usize), ordinal, weak: weak != 0, addend }
        })
        .collect();
    let all = segments(image);
    let base = all.iter().find(|segment| segment.name == "__TEXT").map_or(0, |segment| segment.vmaddr);
    let mut formats = Vec::new();
    let mut pointers = Vec::new();
    for index in 0..word(starts) as usize {
        let info = word(starts + 4 + 4 * index) as usize;
        if info == 0 {
            formats.push(None);
            continue;
        }
        let info = starts + info;
        let half = |at: usize| Le::get_at::<u16>(blob, info + at);
        let (page_size, format) = (u64::from(half(4)), half(6));
        let segment_offset = Le::get_at::<u64>(blob, info + 8);
        formats.push(Some(format));
        for page in 0..usize::from(half(20)) {
            let start = half(22 + 2 * page);
            if start == PAGE_NONE {
                continue;
            }
            let mut address = base + segment_offset + page as u64 * page_size + u64::from(start);
            loop {
                let segment = all.iter().find(|s| s.vmaddr <= address && address < s.vmaddr + s.vmsize)?;
                let raw = Le::get_at::<u64>(image, (segment.fileoff + address - segment.vmaddr) as usize);
                let (pointer, next) = decode(format, raw, base);
                pointers.push((address, pointer));
                if next == 0 {
                    break;
                }
                address += next * if format == 2 || format == 6 { 4 } else { 8 };
            }
        }
    }
    Some(Fixups { import_format, imports, formats, pointers })
}

/// One pointer and its stride count to the next. Formats: 1 arm64e,
/// 2 64-bit (vmaddr targets), 6 64-bit offset, 9 arm64e userland,
/// 12 arm64e userland with 24-bit bind ordinals.
fn decode(format: u16, raw: u64, base: u64) -> (Pointer, u64) {
    match format {
        2 | 6 => {
            let next = bits(raw, 51, 12);
            if bits(raw, 63, 1) != 0 {
                let addend = bits(raw, 24, 8) as i64;
                (Pointer::Bind { import: bits(raw, 0, 24) as u32, addend, auth: None }, next)
            } else {
                let target = bits(raw, 0, 36);
                let target = if format == 2 { target - base } else { target };
                (Pointer::Rebase { target, high8: bits(raw, 36, 8) as u8, auth: None }, next)
            }
        }
        1 | 9 | 12 => {
            let next = bits(raw, 51, 11);
            let ordinal_width = if format == 12 { 24 } else { 16 };
            let auth = (bits(raw, 63, 1) != 0).then(|| Auth {
                key: bits(raw, 49, 2) as u8,
                diversity: bits(raw, 32, 16) as u16,
                address_diversity: bits(raw, 48, 1) != 0,
            });
            let pointer = match (bits(raw, 62, 1) != 0, auth) {
                (true, Some(auth)) => {
                    Pointer::Bind { import: bits(raw, 0, ordinal_width) as u32, addend: 0, auth: Some(auth) }
                }
                (true, None) => {
                    // A 19-bit signed addend.
                    let addend = ((bits(raw, 32, 19) << 45) as i64) >> 45;
                    Pointer::Bind { import: bits(raw, 0, ordinal_width) as u32, addend, auth: None }
                }
                (false, Some(auth)) => Pointer::Rebase { target: bits(raw, 0, 32), high8: 0, auth: Some(auth) },
                (false, None) => {
                    // Format 1 stores a vmaddr; the userland formats an offset.
                    let target = bits(raw, 0, 43);
                    let target = if format == 1 { target - base } else { target };
                    Pointer::Rebase { target, high8: bits(raw, 43, 8) as u8, auth: None }
                }
            };
            (pointer, next)
        }
        format => panic!("chained pointer format {format}"),
    }
}
