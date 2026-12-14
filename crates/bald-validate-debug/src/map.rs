//! Semantic rows of Bald's GNU default map for the small static profile.
//! Line wrapping and column widths are presentation details.
use crate::{Functions, bad, find, unsupported};
use bald_validate::Error;
use bald_validate_elf::{Elf, Section};
use std::collections::BTreeMap;

const HEADER: &str = "Archive member included to satisfy reference by file (symbol)
Memory Configuration
Name Origin Length Attributes
*default* 0x0000000000000000 0xffffffffffffffff
Linker script and memory map";

/// The input spellings come from the link command, in object order.
#[derive(Clone, Copy)]
pub struct Map<'a> {
    pub bytes: &'a [u8],
    pub paths: &'a [&'a [u8]],
}

struct Tokens<'a>(std::str::SplitAsciiWhitespace<'a>);

impl Tokens<'_> {
    fn word(&mut self, expected: &[u8]) -> Result<(), Error> {
        if self.0.next().map(str::as_bytes) != Some(expected) {
            return Err(bad(&format!("map expected {:?}", String::from_utf8_lossy(expected))));
        }
        Ok(())
    }
    fn number(&mut self, value: u64) -> Result<(), Error> {
        let number = self.0.next().and_then(|s| s.strip_prefix("0x")).and_then(|s| u64::from_str_radix(s, 16).ok());
        if number != Some(value) {
            return Err(bad(&format!("map expected {value:#x}")));
        }
        Ok(())
    }
    fn extent(&mut self, name: &[u8], addr: u64, size: u64) -> Result<(), Error> {
        self.word(name)?;
        self.number(addr)?;
        self.number(size)
    }
}

// For a merged section the row reports the location of the first
// string and the *input* size. This is not a contiguous output extent.
fn first_string(s: Section<'_>, out: Section<'_>) -> Result<u64, Error> {
    let first = s.data.split_inclusive(|&v| v == 0).next().ok_or_else(|| unsupported("empty map string row"))?;
    let mut offset = 0;
    for item in out.data.split_inclusive(|&v| v == 0) {
        if first == item {
            return Ok(offset);
        }
        offset += item.len() as u64;
    }
    Err(bad("map string is absent"))
}

// Frame rows can shrink after CIE sharing. Charge each object through its
// last checked FDE, excluding the final terminator.
fn frame_end(
    image: &Elf<'_>,
    sites: &BTreeMap<u64, (usize, u64)>,
    functions: &Functions<'_>,
    start: u64,
) -> Result<u64, Error> {
    let frame = find(image, b".eh_frame")?;
    let mut end = start;
    for f in functions.values().flat_map(|s| &s.functions) {
        let &(_, field) = sites.get(&f.start).ok_or_else(|| unsupported("map requires one FDE per function"))?;
        let pos = field - 8;
        let size = u32::from_le_bytes(frame.data[pos as usize..][..4].try_into().unwrap());
        if frame.addr + pos < start {
            return Err(bad("interleaved map frame rows"));
        }
        end = end.max(frame.addr + pos + 4 + u64::from(size));
    }
    Ok(end)
}

pub(super) fn check(
    map: Map<'_>,
    image: &Elf<'_>,
    debug: &Elf<'_>,
    objects: &[Elf<'_>],
    code: &[Functions<'_>],
) -> Result<(), Error> {
    if map.paths.len() != objects.len()
        || map.paths.iter().any(|name| name.is_empty() || name.iter().any(u8::is_ascii_whitespace))
    {
        return Err(unsupported("expected one simple map path per object"));
    }
    let mut tokens = Tokens(std::str::from_utf8(map.bytes).map_err(|_| bad("map encoding"))?.split_ascii_whitespace());
    for word in HEADER.split_ascii_whitespace() {
        tokens.word(word.as_bytes())?;
    }
    let sites = bald_validate_frames::initial_pc_sites(image)?;
    for &out in debug.sections.iter().skip(1).filter(|s| !matches!(s.name, b".symtab" | b".strtab" | b".shstrtab")) {
        tokens.extent(out.name, out.addr, out.size)?;
        let mut cursor = out.addr;
        for ((obj, functions), &path) in objects.iter().zip(code).zip(map.paths) {
            for (index, &s) in obj.sections.iter().enumerate() {
                if s.name != out.name && !(out.name == b".text" && functions.contains_key(&index)) {
                    continue;
                }
                let (addr, size) = if s.flags == 0x30 {
                    (first_string(s, out)?, s.size)
                } else if out.name == b".eh_frame" {
                    let end = frame_end(image, &sites, functions, cursor)?;
                    (cursor, end - cursor)
                } else if let Some(f) = functions.get(&index) {
                    (f.start, s.size)
                } else {
                    (cursor.checked_next_multiple_of(s.align.max(1)).ok_or_else(|| bad("map alignment"))?, s.size)
                };
                tokens.extent(s.name, addr, size)?;
                tokens.word(path)?;
                if let Some(f) = functions.get(&index) {
                    let [member] = f.functions.as_slice() else {
                        return Err(unsupported("map with multiple functions in one section"));
                    };
                    tokens.number(member.start)?;
                    tokens.word(member.name)?;
                }
                cursor = addr.checked_add(size).ok_or_else(|| bad("map extent"))?;
            }
        }
    }
    for name in [b"_edata".as_slice(), b"__bss_start", b"_end"] {
        let symbol =
            image.symbols.iter().find(|s| s.bind == 1 && s.name == name).ok_or_else(|| bad("map boundary symbol"))?;
        tokens.number(symbol.value)?;
        tokens.word(name)?;
    }
    if tokens.0.next().is_some() {
        return Err(bad("extra map rows"));
    }
    Ok(())
}
