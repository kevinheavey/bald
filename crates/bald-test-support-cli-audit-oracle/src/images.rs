//! What the audit reads back from linked images.

use crate::repr::Repr;

/// A PE32+ image's DLL bit and named export count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeMode {
    pub dll: bool,
    pub exports: u32,
}

impl Repr for PeMode {
    fn repr(&self) -> String {
        (self.dll, u64::from(self.exports)).repr()
    }
}

fn u16_at(data: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?))
}

fn u32_at(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?))
}

/// The output mode of a PE32+ image, as GNU MinGW decides it; `None` for
/// anything else. GNU can emit an empty export directory.
pub fn pe_image_mode(data: Option<&[u8]>) -> Option<PeMode> {
    let data = data?;
    if data.len() < 64 || &data[..2] != b"MZ" {
        return None;
    }
    let pe = usize::try_from(u32_at(data, 60)?).ok()?;
    if data.len() < pe + 140 || &data[pe..pe + 4] != b"PE\0\0" || &data[pe + 24..pe + 26] != b"\x0b\x02" {
        return None;
    }
    let dll = data[pe + 23] & 0x20 != 0;
    let export_rva = u32_at(data, pe + 136)?;
    if export_rva == 0 {
        return Some(PeMode { dll, exports: 0 });
    }
    let sections = usize::from(u16_at(data, pe + 6)?);
    let optional_size = usize::from(u16_at(data, pe + 20)?);
    for index in 0..sections {
        let at = pe + 24 + optional_size + index * 40;
        if at + 40 > data.len() {
            return None;
        }
        let (start, size, offset) = (u32_at(data, at + 12)?, u32_at(data, at + 16)?, u32_at(data, at + 20)?);
        if start <= export_rva && u64::from(export_rva - start) + 28 <= u64::from(size) {
            let at = usize::try_from(offset + export_rva - start).ok()?;
            if at + 28 <= data.len() {
                return Some(PeMode { dll, exports: u32_at(data, at + 24)? });
            }
        }
    }
    None
}

/// A Wasm memory type: flags, minimum, maximum and page-size exponent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmMemory {
    pub flags: u64,
    pub minimum: u64,
    pub maximum: Option<u64>,
    pub exponent: u64,
}

impl Repr for WasmMemory {
    fn repr(&self) -> String {
        format!(
            "({}, {}, {}, {})",
            self.flags,
            self.minimum,
            self.maximum.map_or_else(|| "None".to_owned(), |maximum| maximum.to_string()),
            self.exponent
        )
    }
}

fn uleb(data: &[u8], mut at: usize) -> Option<(u64, usize)> {
    let mut value = 0u64;
    for shift in (0..70).step_by(7) {
        let byte = *data.get(at)?;
        at += 1;
        value |= u64::from(byte & 127).checked_shl(shift).unwrap_or(0);
        if byte < 128 {
            return Some((value, at));
        }
    }
    None
}

/// The first defined (or, with `imported`, imported) memory of a Wasm
/// module. The fixture has no external symbols, so with `--import-memory`
/// the memory is its first import.
pub fn wasm_memory_type(data: Option<&[u8]>, imported: bool) -> Option<WasmMemory> {
    let data = data?;
    if data.get(..8)? != b"\0asm\x01\0\0\0" {
        return None;
    }
    let mut at = 8;
    while at < data.len() {
        let kind = data[at];
        let (size, start) = uleb(data, at + 1)?;
        at = start.checked_add(usize::try_from(size).ok()?)?;
        if kind != if imported { 2 } else { 5 } {
            continue;
        }
        let payload = &data[start.min(data.len())..at.min(data.len())];
        let (count, mut pos) = uleb(payload, 0)?;
        if count == 0 {
            return None;
        }
        if imported {
            for _ in 0..2 {
                let (size, next) = uleb(payload, pos)?;
                pos = next.checked_add(usize::try_from(size).ok()?)?;
            }
            if *payload.get(pos)? != 2 {
                return None;
            }
            pos += 1;
        }
        let (flags, pos) = uleb(payload, pos)?;
        let (minimum, pos) = uleb(payload, pos)?;
        let (maximum, pos) = if flags & 1 != 0 {
            let (maximum, pos) = uleb(payload, pos)?;
            (Some(maximum), pos)
        } else {
            (None, pos)
        };
        let exponent = if flags & 8 != 0 { uleb(payload, pos)?.0 } else { 16 };
        return Some(WasmMemory { flags, minimum, maximum, exponent });
    }
    None
}

/// A 64-bit Mach-O image's file type and whether dyld loads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MachoKind {
    pub filetype: u32,
    pub dynamic: bool,
}

impl Repr for MachoKind {
    fn repr(&self) -> String {
        (u64::from(self.filetype), self.dynamic).repr()
    }
}

/// The file type and `MH_DYLDLINK` flag of a little-endian 64-bit Mach-O.
pub fn macho_kind(data: Option<&[u8]>) -> Option<MachoKind> {
    let data = data?;
    if data.len() < 32 || &data[..4] != b"\xcf\xfa\xed\xfe" {
        return None;
    }
    Some(MachoKind { filetype: u32_at(data, 12)?, dynamic: data[24] & 4 != 0 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_memory_reads_limits_and_page_size() {
        // Header, then a memory section: one memory, flags 9 (max, page
        // size), minimum 7, maximum 9, exponent 0.
        let module = b"\0asm\x01\0\0\0\x05\x05\x01\x09\x07\x09\x00";
        let memory = wasm_memory_type(Some(module), false).unwrap();
        assert_eq!(memory, WasmMemory { flags: 9, minimum: 7, maximum: Some(9), exponent: 0 });
        assert_eq!(memory.repr(), "(9, 7, 9, 0)");
        assert_eq!(wasm_memory_type(Some(module), true), None);
        assert_eq!(wasm_memory_type(Some(&module[..12]), false), None);
    }

    #[test]
    fn modes_repr_as_python_tuples() {
        assert_eq!(PeMode { dll: true, exports: 0 }.repr(), "(True, 0)");
        assert_eq!(MachoKind { filetype: 6, dynamic: true }.repr(), "(6, True)");
        assert_eq!(None::<PeMode>.repr(), "None");
    }
}
