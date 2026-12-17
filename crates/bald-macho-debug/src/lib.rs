pub mod address;

use bald_binary_read::Cursor;
use bald_macho_input::MachoObject;
use std::path::{Path, PathBuf};

/// Resolves the absolute paths a debug map's `N_OSO` entries should name.
///
/// A debug-map consumer resolves this path in its own process. Emitting the
/// relative command-line spelling therefore makes `dsymutil` lose the object
/// as soon as it runs from another directory. Absolute inputs need no process
/// context; relative inputs resolve the current directory once through
/// this resolver and propagate a failed lookup rather than writing a broken
/// map.
pub struct OsoPathResolver {
    cwd: Option<PathBuf>,
    zero_dates: bool,
}
impl Default for OsoPathResolver {
    fn default() -> Self {
        Self { cwd: None, zero_dates: bald_env::macho_zero_ar_date() }
    }
}

impl OsoPathResolver {
    /// The source object's mtime, or the archive member's ar_date. An
    /// archive may hold several members of one name, and a universal one a
    /// slice per architecture: the member is the one holding `object`.
    pub fn timestamp(&self, name: &str, object: &bald_macho_input::MachoObject<'_>) -> std::io::Result<u64> {
        if self.zero_dates {
            return Ok(0);
        }
        // Staged by this link: the file is published only at commit.
        if object.lto_generated {
            return Ok(u64::from(object.lto_mtime));
        }
        // `archive(member)`, where either may hold parentheses: the archive
        // is the first prefix that is a file, unless the whole name is one.
        let is_file = |path: &str| std::fs::metadata(bald_input_file_name::path(path)).is_ok_and(|m| m.is_file());
        let split = (name.strip_suffix(')').filter(|_| !is_file(name))).and_then(|inner| {
            inner
                .match_indices('(')
                .map(|(at, _)| (&inner[..at], &inner[at + 1..]))
                .find(|(archive, _)| is_file(archive))
        });
        if let Some((archive, member)) = split {
            let file = std::fs::read(bald_input_file_name::path(archive))?;
            let bytes = if bald_macho_fat::is_fat(&file) {
                bald_macho_fat::fat_slice_for(archive, &file, object.cputype, Some(object.cpusubtype))
                    .map_err(std::io::Error::other)?
            } else {
                &file[..]
            };
            let wanted = bald_input_file_name::restore(member.as_bytes());
            let (mut offset, mut names, mut first) = (8, &[][..], None);
            while let Ok(header) = bald_ar::Header::at(bytes, offset) {
                let Some(found) = header.regular_member(bytes, &mut names) else {
                    break;
                };
                if found.name == Some(wanted.as_ref()) {
                    let date = std::str::from_utf8(&bytes[offset + 16..offset + 28])
                        .ok()
                        .and_then(|value| value.trim().parse().ok())
                        .unwrap_or(0);
                    if found.data.starts_with(object.data) && found.data.len() - object.data.len() < 8 {
                        return Ok(date);
                    }
                    first.get_or_insert(date);
                }
                offset = found.next;
            }
            return first.ok_or_else(|| std::io::Error::other("debug-map archive member is missing"));
        }
        let metadata = match std::fs::metadata(bald_input_file_name::path(name)) {
            Ok(metadata) => metadata,
            // In-memory LTO objects have no filesystem timestamp.
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(0),
            Err(error) => return Err(error),
        };
        Ok(metadata.modified()?.duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_secs())
    }

    pub fn resolve(&mut self, name: &str) -> std::io::Result<Vec<u8>> {
        self.resolve_with(name, std::env::current_dir)
    }

    fn resolve_with(
        &mut self,
        name: &str,
        resolve_cwd: impl FnOnce() -> std::io::Result<PathBuf>,
    ) -> std::io::Result<Vec<u8>> {
        // An archive member is spelled `libfoo.a(bar.o)`; only the part before
        // the parenthesis is a path.
        let (path, member) = match name.find('(') {
            Some(i) if name.ends_with(')') => (&name[..i], &name[i..]),
            _ => (name, ""),
        };
        let path = bald_input_file_name::path(path);
        if path.is_absolute() {
            return Ok(oso_name(&path, member));
        }
        if let Some(cwd) = self.cwd.as_deref() {
            return Ok(oso_name(&cwd.join(path.as_ref()), member));
        }
        let cwd = resolve_cwd()?;
        let resolved = oso_name(&cwd.join(path.as_ref()), member);
        self.cwd = Some(cwd);
        Ok(resolved)
    }
}

/// Apply ld64's byte prefix to an absolute N_OSO name, for cold and retained links.
pub fn strip_oso_prefix(path: &mut Vec<u8>, prefix: Option<&str>) {
    if let Some(prefix) = prefix {
        let prefix = bald_input_file_name::decode(prefix);
        if path.starts_with(&prefix) {
            path.drain(..prefix.len());
        }
    }
}

fn oso_name(path: &Path, member: &str) -> Vec<u8> {
    let mut bytes = path.as_os_str().as_encoded_bytes().to_vec();
    bytes.extend_from_slice(&bald_input_file_name::restore(member.as_bytes()));
    bytes
}

/// The source path a debug-info object was compiled from.
///
/// Needed for the DEBUG MAP: ld64 does not copy DWARF into the linked image,
/// it emits stabs naming each object file (N_OSO) and the source it came from
/// (N_SO), and the debugger reads the DWARF out of the objects on demand.
/// Nothing else in the object carries that path — clang emits no stabs — so
/// it has to come from the compile unit's `DW_AT_name`.
///
/// Only the first DIE of a source-bearing unit is read, which is the one
/// attribute this needs; anything unrecognised makes it give up rather than
/// guess, and the caller falls back to the object's own path.
pub fn dwarf_source_path(obj: &MachoObject) -> Option<String> {
    // Split objects have thousands of sections: find the DWARF ones once,
    // rather than scanning them all for each name the parse asks for.
    let dwarf: Vec<&bald_macho_input::MachoSection> =
        obj.sections.iter().filter(|s| s.in_segment(bald_macho_types::Segment::Dwarf)).collect();
    let sect =
        |name: &str| -> Option<&[u8]> { dwarf.iter().find(|s| s.sectname == name).map(|s| obj.section_bytes(s)) };
    source_path(sect)
}

fn source_path<'a>(sect: impl Fn(&str) -> Option<&'a [u8]>) -> Option<String> {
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
        })?;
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
                        skip_form::<WIDE>(&mut p, form, addr_size, version)?;
                    }
                    *value = None;
                }
            }
        } else {
            if implicit.is_none() {
                skip_form::<WIDE>(&mut p, form, addr_size, version)?;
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
    p.skip(end + 1)?;
    std::str::from_utf8(&rest[..end]).ok()
}

/// Advance past one attribute value. Returns None for any form whose size
/// cannot be determined, which aborts the whole read rather than desynchronise.
fn skip_form<const WIDE: bool>(p: &mut Cursor<'_>, form: u64, addr_size: u8, version: u16) -> Option<()> {
    let n = match form {
        0x01 => usize::from(addr_size),                   // addr (64-bit targets only, as here)
        0x0b | 0x0c | 0x11 | 0x25 | 0x29 => 1,            // data1, flag, ref1, strx1, addrx1
        0x05 | 0x12 | 0x26 | 0x2a => 2,                   // data2, ref2, strx2, addrx2
        0x27 | 0x2b => 3,                                 // strx3, addrx3
        0x06 | 0x13 | 0x28 | 0x2c => 4,                   // data4, ref4, strx4, addrx4
        0x07 | 0x14 | 0x20 => 8,                          // data8, ref8, ref_sig8
        0x1e => 16,                                       // data16
        0x08 => return read_string(p).map(|_| ()),        // string
        0x09 | 0x18 => p.read_uleb128().ok()? as usize,   // block, exprloc
        0x0a => p.read_u8()? as usize,                    // block1
        0x03 => p.read_u16_le()? as usize,                // block2: a u16 length, then the bytes
        0x04 => p.read_u32_le()? as usize,                // block4: a u32 length, then the bytes
        0x19 => 0,                                        // flag_present
        0x0d => return p.read_sleb128().ok().map(|_| ()), // sdata
        // udata, ref_udata, strx, addrx, loclistx, rnglistx
        0x0f | 0x15 | 0x1a | 0x1b | 0x22 | 0x23 => return p.read_uleb128().ok().map(|_| ()),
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
            let f = p.read_uleb128().ok()?;
            return skip_form::<WIDE>(p, f, addr_size, version);
        }
        _ => return None,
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
        assert!(super::skip_form::<true>(&mut p, 0x16, 4, 3).is_none());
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
mod path_tests {
    use super::*;

    #[test]
    fn relative_oso_paths_share_one_resolved_working_directory() {
        let mut resolver = OsoPathResolver::default();
        let build = PathBuf::from("build-root");
        let first = resolver.resolve_with("one.o", || Ok(build.clone())).unwrap();
        let second =
            resolver.resolve_with("lib.a(two.o)", || panic!("cached working directory should be reused")).unwrap();
        assert_eq!(first, build.join("one.o").as_os_str().as_encoded_bytes());
        assert_eq!(second, format!("{}(two.o)", build.join("lib.a").display()).as_bytes());
    }

    #[test]
    fn absolute_oso_paths_need_no_working_directory() {
        let mut resolver = OsoPathResolver::default();
        let archive = std::env::current_dir().unwrap().join("objects/lib.a");
        let name = format!("{}(member.o)", archive.display());
        let path = resolver
            .resolve_with(&name, || panic!("absolute object path must not query the working directory"))
            .unwrap();
        assert_eq!(path, name.as_bytes());
        assert!(resolver.cwd.is_none());
    }

    #[test]
    fn relative_oso_path_preserves_a_working_directory_failure() {
        let mut resolver = OsoPathResolver::default();
        let error = resolver
            .resolve_with("object.o", || {
                Err(std::io::Error::new(std::io::ErrorKind::NotFound, "working directory was removed"))
            })
            .unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
        assert!(resolver.cwd.is_none());
    }
}

#[cfg(test)]
mod unit_headers;
