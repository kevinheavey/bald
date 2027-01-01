//! A Mach-O object's identity as a final link reads it.
//!
//! A final Mach-O link never copies `__DWARF` sections into its image: the
//! debug map names each object and the source its first compile unit names
//! ([`source_path`]), and the debugger reads the DWARF from the object. A
//! Rust debug build's objects are mostly DWARF (88% of the bytes of the
//! rlibs a typst edit rewrites), which change detection hashed whole.
//! [`hash`] covers every other byte, the place and length of each section
//! it leaves out, and the source path the link takes from them.

use bald_binary_read::Cursor;
use bald_failure::Failure;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const MH_OBJECT: u32 = 1;
const LC_SEGMENT_64: u32 = 0x19;
const SECTION_TYPE: u32 = 0xff;
const S_REGULAR: u32 = 0;
/// Zero-fill section types, whose bytes are not in the file.
const ZEROFILL: [u32; 3] = [0x1, 0xc, 0x12];

/// A 64-bit little-endian Mach-O object's hash without the contents of its
/// regular `__DWARF` sections, and with the debug map's source path; none for
/// anything else or anything malformed. Its domain is its own: it equals no
/// hash of whole bytes but by collision.
pub fn hash(bytes: &[u8]) -> Option<u128> {
    hash_named(bytes, 0)
}

/// [`hash`] of an archive member whose first `name` bytes are its BSD
/// inline name (`#1/<name>`), the object after it; the name is hashed as
/// it is.
pub fn hash_named(member: &[u8], name: usize) -> Option<u128> {
    let (name, bytes) = member.split_at_checked(name)?;
    let u32_at = |at| bald_binary_read::read_u32_le(bytes, at);
    if u32_at(0)? != MH_MAGIC_64 || u32_at(12)? != MH_OBJECT {
        return None;
    }
    let (ncmds, commands_end) = (u32_at(16)?, 32usize.checked_add(usize::try_from(u32_at(20)?).ok()?)?);
    if commands_end > bytes.len() {
        return None;
    }
    // Every `__DWARF` section, in load-command order: (name, file range,
    // whether its bytes are left out).
    let mut dwarf: Vec<(&[u8], usize, usize, bool)> = Vec::new();
    let mut at = 32;
    for _ in 0..ncmds {
        let (cmd, size) = (u32_at(at)?, usize::try_from(u32_at(at + 4)?).ok()?);
        let end = at.checked_add(size).filter(|&end| size >= 8 && end <= commands_end)?;
        if cmd == LC_SEGMENT_64 {
            let nsects = usize::try_from(u32_at(at + 64)?).ok()?;
            if nsects.checked_mul(80)?.checked_add(72)? > size {
                return None;
            }
            for section in (0..nsects).map(|index| at + 72 + index * 80) {
                if trimmed(&bytes[section + 16..section + 32]) != b"__DWARF" {
                    continue;
                }
                let length = usize::try_from(bald_binary_read::read_u64_le(bytes, section + 40)?).ok()?;
                let offset = usize::try_from(u32_at(section + 48)?).ok()?;
                let kind = u32_at(section + 64)? & SECTION_TYPE;
                let (start, stop) = if ZEROFILL.contains(&kind) || length == 0 {
                    (0, 0)
                } else {
                    (offset, offset.checked_add(length).filter(|&stop| stop <= bytes.len())?)
                };
                let name = trimmed(&bytes[section..section + 16]);
                dwarf.push((name, start, stop, kind == S_REGULAR && stop > start && start >= commands_end));
            }
        }
        at = end;
    }
    let mut left: Vec<(usize, usize)> = dwarf.iter().filter(|s| s.3).map(|s| (s.1, s.2)).collect();
    left.sort_unstable();
    if left.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return None;
    }
    let mut hasher = twox_hash::XxHash3_128::new();
    hasher.write(b"bald: Mach-O object without __DWARF\0");
    hasher.write(&(name.len() as u64).to_le_bytes());
    hasher.write(name);
    hasher.write(&(bytes.len() as u64).to_le_bytes());
    let mut from = 0;
    for (start, stop) in left {
        hasher.write(&bytes[from..start]);
        hasher.write(&(start as u64).to_le_bytes());
        hasher.write(&((stop - start) as u64).to_le_bytes());
        from = stop;
    }
    hasher.write(&bytes[from..]);
    let sect = |name: &str| {
        (dwarf.iter()).find(|section| section.0 == name.as_bytes()).map(|section| &bytes[section.1..section.2])
    };
    match source_path(sect) {
        Some(path) => {
            hasher.write(&[1]);
            hasher.write(&(path.len() as u64).to_le_bytes());
            hasher.write(path.as_bytes());
        }
        None => hasher.write(&[0]),
    }
    Some(hasher.finish_128())
}

/// A fixed-width Mach-O name up to its first NUL.
fn trimmed(name: &[u8]) -> &[u8] {
    &name[..name.iter().position(|&byte| byte == 0).unwrap_or(name.len())]
}

/// The source path a debug map's `N_SO` names for an object: its first
/// compile unit's `DW_AT_name`, after its `DW_AT_comp_dir` when relative.
/// `sect` gives a `__DWARF` section's bytes by name.
pub fn source_path<'a>(sect: impl Fn(&str) -> Option<&'a [u8]>) -> Option<String> {
    let info = sect("__debug_info")?;

    // All cursor reads are bounds checked and return None past the end.
    let mut units = Cursor::new(info);
    while !units.is_done() {
        let initial = units.read_u32_le()?;
        let wide = initial == u32::MAX;
        let size = if wide { units.read_u64_le()? } else { u64::from(initial) };
        if !wide && initial >= 0xffff_fff0 {
            return None;
        }
        let size = usize::try_from(size).ok()?;
        let body = units.take(size)?;
        let source = if wide { unit_source_path::<true>(&sect, body) } else { unit_source_path::<false>(&sect, body) };
        if source.is_some() {
            return source;
        }
    }
    None
}

fn unit_source_path<'a, const WIDE: bool>(sect: &impl Fn(&str) -> Option<&'a [u8]>, body: &[u8]) -> Option<String> {
    let abbrev = sect("__debug_abbrev")?;
    // Unit-local bounds prevent a truncated header from borrowing the next unit.
    let mut p = Cursor::new(body);
    let version = p.read_u16_le()?;
    if !(2..=5).contains(&version) {
        return None;
    }
    let (abbrev_off, addr_size) = if version == 5 {
        let unit_type = p.read_u8()?;
        let addr_size = p.read_u8()?;
        let off = read_offset(&mut p, WIDE)?;
        p.skip(match unit_type {
            1 | 3 => 0,
            4 | 5 => 8,
            // A type DIE names a type, not a source file. Continue to the
            // next compilation unit rather than claiming its name as N_SO.
            2 | 6 => return None,
            _ => return None,
        })
        .ok()?;
        (off, addr_size)
    } else {
        let off = read_offset(&mut p, WIDE)?;
        (off, p.read_u8()?)
    };
    if !matches!(addr_size, 4 | 8) {
        return None;
    }

    let code = p.read_uleb128().ok()?;
    let mut a = Cursor::new(abbrev.get(usize::try_from(abbrev_off).ok()?..)?);
    loop {
        let c = a.read_uleb128().ok()?;
        if c == 0 {
            return None; // end of table without finding it
        }
        let _tag = a.read_uleb128().ok()?;
        let _has_children = a.read_u8()?;
        if c == code {
            break;
        }
        loop {
            let at = a.read_uleb128().ok()?;
            let form = a.read_uleb128().ok()?;
            if form == 0x21 {
                a.read_uleb128().ok()?; // DW_FORM_implicit_const carries its value here
            }
            if at == 0 && form == 0 {
                break;
            }
        }
    }

    // Indexed strings are resolved after the attributes: their base can
    // follow DW_AT_name, and later units can own a different contribution.
    // Both, not just the name: DWARF records a compile unit's name exactly as
    // the compiler was given it, so `clang -c d1.c` yields the bare "d1.c".
    // ld64 emits the directory as its own N_SO ahead of the base name, and a
    // debugger has nothing to resolve a relative path against otherwise.
    const DW_AT_NAME: u64 = 0x03;
    const DW_AT_COMP_DIR: u64 = 0x1b;
    let mut name: Option<&str> = None;
    let mut comp_dir: Option<&str> = None;
    let mut name_index = None;
    let mut dir_index = None;
    let mut string_base = None;
    loop {
        let at = a.read_uleb128().ok()?;
        let form = a.read_uleb128().ok()?;
        let implicit = if form == 0x21 { Some(a.read_sleb128().ok()?) } else { None };
        if at == 0 && form == 0 {
            break;
        }
        if at == 0x72 {
            // DW_AT_str_offsets_base
            string_base = Some(read_offset(&mut p, WIDE)?);
        } else if at == DW_AT_NAME || at == DW_AT_COMP_DIR {
            let (value, index) =
                if at == DW_AT_NAME { (&mut name, &mut name_index) } else { (&mut comp_dir, &mut dir_index) };
            match form {
                0x1a => *index = Some(p.read_uleb128().ok()?),
                0x25 => *index = Some(u64::from(p.read_u8()?)),
                0x26 => *index = Some(u64::from(p.read_u16_le()?)),
                0x27 => *index = Some(u64::from(u32::from_le_bytes([p.read_u8()?, p.read_u8()?, p.read_u8()?, 0]))),
                0x28 => *index = Some(u64::from(p.read_u32_le()?)),
                0x08 => *value = read_string(&mut p), // DW_FORM_string, inline
                // DW_FORM_strp and DW_FORM_line_strp index different string sections.
                0x0e | 0x1f => {
                    let off = usize::try_from(read_offset(&mut p, WIDE)?).ok()?;
                    let section = if form == 0x0e { "__debug_str" } else { "__debug_line_str" };
                    *value = cstr_at(sect(section)?, off);
                }
                _ => {
                    // Step over other forms so the next attribute reads from its own offset.
                    // DW_FORM_implicit_const occupies no bytes in the DIE.
                    if implicit.is_none() {
                        skip_form::<WIDE>(&mut p, form, addr_size, version).ok()?;
                    }
                    *value = None;
                }
            }
        } else {
            if implicit.is_none() {
                skip_form::<WIDE>(&mut p, form, addr_size, version).ok()?;
            }
            continue;
        }

        if (name.is_some() || name_index.is_some())
            && (comp_dir.is_some() || dir_index.is_some())
            && (string_base.is_some() || (name_index.is_none() && dir_index.is_none()))
        {
            break;
        }
    }
    let table = if name_index.is_some() || dir_index.is_some() {
        Some((indexed_table(sect("__debug_str_offs")?, string_base)?, sect("__debug_str")?))
    } else {
        None
    };
    let strx = |index| {
        let (table, strings) = table?;
        indexed_string(table, strings, index)
    };
    let name = name.or_else(|| strx(name_index?))?;
    let comp_dir = comp_dir.or_else(|| strx(dir_index?));
    Some(match comp_dir {
        Some(dir) if !name.starts_with('/') && !dir.is_empty() => {
            let dir = dir.trim_end_matches('/');
            let mut path = String::with_capacity(dir.len() + 1 + name.len());
            path.push_str(dir);
            path.push('/');
            path.push_str(name);
            path
        }
        _ => name.to_string(),
    })
}

fn indexed_table(offs: &[u8], base: Option<u64>) -> Option<(&[u8], bool)> {
    let mut header = Cursor::new(offs);
    let base = base.map(usize::try_from).transpose().ok()?;
    while !header.is_done() {
        let initial = header.read_u32_le()?;
        let wide = initial == u32::MAX;
        let length = if wide { header.read_u64_le()? } else { u64::from(initial) };
        let start = header.position();
        let mut table = Cursor::new(header.take(usize::try_from(length).ok()?)?);
        if table.read_u16_le()? != 5 || table.read_u16_le()? != 0 {
            return None;
        }
        let entries = start + table.position();
        let requested = base.unwrap_or(entries);
        if (entries..=header.position()).contains(&requested) {
            return Some((offs.get(requested..header.position())?, wide));
        }
    }
    None
}

fn indexed_string<'a>((entries, wide): (&[u8], bool), strings: &'a [u8], index: u64) -> Option<&'a str> {
    let width = if wide { 8 } else { 4 };
    let at = usize::try_from(index).ok()?.checked_mul(width)?;
    let mut value = Cursor::at(entries, at)?;
    cstr_at(strings, usize::try_from(read_offset(&mut value, wide)?).ok()?)
}

fn read_offset(p: &mut Cursor<'_>, wide: bool) -> Option<u64> {
    if wide { p.read_u64_le() } else { p.read_u32_le().map(u64::from) }
}

fn cstr_at(sec: &[u8], off: usize) -> Option<&str> {
    read_string(&mut Cursor::at(sec, off)?)
}

fn read_string<'a>(p: &mut Cursor<'a>) -> Option<&'a str> {
    let rest = p.remaining();
    let end = rest.iter().position(|&b| b == 0)?;
    p.skip(end + 1).ok()?;
    std::str::from_utf8(&rest[..end]).ok()
}

/// Advance past one attribute value. Returns None for any form whose size
/// cannot be determined, which aborts the whole read rather than desynchronise.
fn skip_form<const WIDE: bool>(p: &mut Cursor<'_>, form: u64, addr_size: u8, version: u16) -> Result<(), Failure> {
    let n = match form {
        0x01 => usize::from(addr_size),        // addr (64-bit targets only, as here)
        0x0b | 0x0c | 0x11 | 0x25 | 0x29 => 1, // data1, flag, ref1, strx1, addrx1
        0x05 | 0x12 | 0x26 | 0x2a => 2,        // data2, ref2, strx2, addrx2
        0x27 | 0x2b => 3,                      // strx3, addrx3
        0x06 | 0x13 | 0x28 | 0x2c => 4,        // data4, ref4, strx4, addrx4
        0x07 | 0x14 | 0x20 => 8,               // data8, ref8, ref_sig8
        0x1e => 16,                            // data16
        0x08 => return read_string(p).map(|_| ()).ok_or(Failure::Malformed), // string
        0x09 | 0x18 => p.read_uleb128().map_err(|_| Failure::Malformed)? as usize, // block, exprloc
        0x0a => p.read_u8().ok_or(Failure::Malformed)? as usize, // block1
        0x03 => p.read_u16_le().ok_or(Failure::Malformed)? as usize, // block2: a u16 length, then the bytes
        0x04 => p.read_u32_le().ok_or(Failure::Malformed)? as usize, // block4: a u32 length, then the bytes
        0x19 => 0,                             // flag_present
        0x0d => return p.read_sleb128().ok().map(|_| ()).ok_or(Failure::Malformed), // sdata
        // udata, ref_udata, strx, addrx, loclistx, rnglistx
        0x0f | 0x15 | 0x1a | 0x1b | 0x22 | 0x23 => return p.read_uleb128().ok().map(|_| ()).ok_or(Failure::Malformed),
        0x10 if version == 2 => usize::from(addr_size), // DWARF 2 ref_addr
        0x0e | 0x10 | 0x17 | 0x1f => {
            if WIDE {
                8
            } else {
                4
            }
        } // strp, ref_addr, sec_offset, line_strp
        0x16 => {
            // indirect: the form itself is in the data
            let f = p.read_uleb128().map_err(|_| Failure::Malformed)?;
            return skip_form::<WIDE>(p, f, addr_size, version);
        }
        _ => return Err(Failure::Malformed),
    };
    p.skip(n)
}

#[cfg(test)]
mod leb_tests {
    use super::Cursor;

    #[test]
    fn indirect_ref_addr_uses_address_size_only_in_dwarf_two() {
        // DW_FORM_indirect carries the actual form in the data. Give each
        // width a different following byte so a wrong skip cannot pass.
        let bytes = [0x10, 1, 2, 3, 4, 5, 6, 7, 8, 9];
        for (version, narrow, wide) in [(2, 9, 5), (3, 5, 9), (5, 5, 9)] {
            let mut p = Cursor::new(&bytes);
            super::skip_form::<false>(&mut p, 0x16, 8, version).unwrap();
            assert_eq!(p.read_u8(), Some(narrow));
            let mut p = Cursor::new(&bytes);
            super::skip_form::<true>(&mut p, 0x16, 4, version).unwrap();
            assert_eq!(p.read_u8(), Some(wide));
        }
        let mut p = Cursor::new(&bytes[..8]);
        assert!(super::skip_form::<true>(&mut p, 0x16, 4, 3).is_err());
    }

    #[test]
    fn sized_blocks_skip_their_contents() {
        // block2: length 3, three bytes, then the next value.
        let block2 = [3, 0, 0xaa, 0xbb, 0xcc, 0x42];
        let mut p = Cursor::new(&block2);
        super::skip_form::<false>(&mut p, 0x03, 8, 4).unwrap();
        assert_eq!(p.read_u8(), Some(0x42));
        let block4 = [2, 0, 0, 0, 0xaa, 0xbb, 0x42];
        let mut p = Cursor::new(&block4);
        super::skip_form::<false>(&mut p, 0x04, 8, 4).unwrap();
        assert_eq!(p.read_u8(), Some(0x42));
    }
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod unit_headers;
