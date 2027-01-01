//! What an rlib's members put where their order in the link is their
//! meaning: initializer arrays and the like, and the sections a
//! `__start_`/`__stop_` pair spans, of ELF or WebAssembly objects. Two rlibs that change order and both
//! put something in one such section would see their parts change order.

use bald_elf_types::{SHF_ALLOC, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOTE, SHT_PREINIT_ARRAY, is_c_identifier};
use bald_failure::Failure;
use rustc_hash::FxHashSet;

/// The ordered output sections the members of `archive` that its symbol
/// map names contribute to, or `None` if one cannot be read.
pub(crate) fn ordered_sections(archive: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut members: Vec<usize> = bald_ar::gnu_symbols(archive)?.map(|(_, offset)| offset).collect();
    members.sort_unstable();
    members.dedup();
    let mut keys = FxHashSet::default();
    for offset in members {
        let header = bald_ar::Header::at(archive, offset).ok()?;
        let size = bald_ar::decimal_field(header.size_field())?;
        let mut body = bald_ar::member_body(archive, header.body_start(), size)?;
        if let Some(length) = header.name_field().strip_prefix(b"#1/") {
            body = body.get(bald_ar::decimal_field(length)?..)?;
        }
        member(body, &mut keys).ok()?;
    }
    Some(keys.into_iter().collect())
}

fn member(elf: &[u8], keys: &mut FxHashSet<Vec<u8>>) -> Result<(), Failure> {
    if elf.starts_with(b"\0asm") {
        return wasm(elf, keys);
    }
    if elf.get(..4).ok_or(Failure::Malformed)? != b"\x7fELF" {
        return Err(Failure::Malformed);
    }
    let wide = match elf.get(4).ok_or(Failure::Malformed)? {
        1 => false,
        2 => true,
        _ => return Err(Failure::Malformed),
    };
    let big = match elf.get(5).ok_or(Failure::Malformed)? {
        1 => false,
        2 => true,
        _ => return Err(Failure::Malformed),
    };
    if bald_elf64_view::Elf64View::parse(elf).is_ok_and(|view| bald_elf64_view::own_tables::any(view, elf)) {
        keys.insert(b".data".to_vec());
    }
    let read = |at: usize, size: usize| -> Option<u64> {
        let bytes = elf.get(at..at.checked_add(size)?)?;
        let fold = |value: u64, &byte: &u8| value << 8 | u64::from(byte);
        Some(if big { bytes.iter().fold(0, fold) } else { bytes.iter().rev().fold(0, fold) })
    };
    let word = if wide { 8 } else { 4 };
    let (shoff, entsize, count, strndx) = if wide {
        (
            read(0x28, 8).ok_or(Failure::Malformed)?,
            read(0x3A, 2).ok_or(Failure::Malformed)?,
            read(0x3C, 2).ok_or(Failure::Malformed)?,
            read(0x3E, 2).ok_or(Failure::Malformed)?,
        )
    } else {
        (
            read(0x20, 4).ok_or(Failure::Malformed)?,
            read(0x2E, 2).ok_or(Failure::Malformed)?,
            read(0x30, 2).ok_or(Failure::Malformed)?,
            read(0x32, 2).ok_or(Failure::Malformed)?,
        )
    };
    if shoff == 0 {
        return Ok(());
    }
    let shoff = usize::try_from(shoff).map_err(|_| Failure::DoesNotFit)?;
    let entsize = usize::try_from(entsize).map_err(|_| Failure::DoesNotFit)?;
    if entsize < if wide { 64 } else { 40 } {
        return Err(Failure::Malformed);
    }
    let header = |i: usize| shoff.checked_add(i.checked_mul(entsize)?);
    // Fields of section header `i`: type, flags, offset, size, link.
    let field = |i: usize| -> Option<(u32, u64, u64, u64, u64)> {
        let at = header(i)?;
        let (flags, offset, size, link) = if wide { (8, 0x18, 0x20, 0x28) } else { (8, 0x10, 0x14, 0x18) };
        Some((
            u32::try_from(read(at + 4, 4)?).ok()?,
            read(at + flags, word)?,
            read(at + offset, word)?,
            read(at + size, word)?,
            read(at + link, 4)?,
        ))
    };
    // More sections than the header's fields hold are counted in section 0.
    let (_, _, _, size0, link0) = field(0).ok_or(Failure::Malformed)?;
    let count = usize::try_from(if count == 0 { size0 } else { count }).map_err(|_| Failure::DoesNotFit)?;
    let strndx = usize::try_from(if strndx == 0xffff { link0 } else { strndx }).map_err(|_| Failure::DoesNotFit)?;
    let (_, _, names_at, names_size, _) = field(strndx).ok_or(Failure::Malformed)?;
    let names = elf
        .get(
            usize::try_from(names_at).map_err(|_| Failure::DoesNotFit)?
                ..usize::try_from(names_at.checked_add(names_size).ok_or(Failure::DoesNotFit)?)
                    .map_err(|_| Failure::DoesNotFit)?,
        )
        .ok_or(Failure::Malformed)?;
    for i in 1..count {
        let (kind, flags, _, size, _) = field(i).ok_or(Failure::Malformed)?;
        if flags & SHF_ALLOC == 0 || size == 0 {
            continue;
        }
        let name_at = usize::try_from(read(header(i).ok_or(Failure::Malformed)?, 4).ok_or(Failure::Malformed)?)
            .map_err(|_| Failure::DoesNotFit)?;
        let name = names.get(name_at..).ok_or(Failure::Malformed)?;
        let name = &name[..name.iter().position(|&b| b == 0).ok_or(Failure::Malformed)?];
        let arrayed = matches!(kind, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY);
        // `.init_array.00100` goes with `.init_array`: by priority, then in order.
        let stem = |prefix: &[u8]| name.starts_with(prefix);
        let key: Option<&[u8]> = if arrayed {
            Some(match kind {
                SHT_INIT_ARRAY => b".init_array",
                SHT_FINI_ARRAY => b".fini_array",
                _ => b".preinit_array",
            })
        } else if let Some(prefix) =
            [&b".init_array"[..], b".fini_array", b".preinit_array", b".ctors", b".dtors", b".init", b".fini"]
                .into_iter()
                .find(|prefix| stem(prefix))
        {
            Some(prefix)
        } else if kind == SHT_NOTE && name != b".note.gnu.property"
            || is_c_identifier(name)
            || bald_elf_replace_elf::custom::is_custom(name, flags)
        {
            Some(name)
        } else {
            None
        };
        if let Some(key) = key {
            keys.insert(key.to_vec());
        }
    }
    Ok(())
}

/// A WebAssembly object's initializers run in the link's order, and its data
/// segments named as C identifiers are spanned by `__start_`/`__stop_`.
fn wasm(module: &[u8], keys: &mut FxHashSet<Vec<u8>>) -> Result<(), Failure> {
    let mut at = 8;
    while at < module.len() {
        let id = *module.get(at).ok_or(Failure::Malformed)?;
        at += 1;
        let size = leb(module, &mut at).ok_or(Failure::Malformed)?;
        let body = module.get(at..at.checked_add(size).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
        at += size;
        if id != 0 {
            continue;
        }
        let mut cursor = 0;
        let length = leb(body, &mut cursor).ok_or(Failure::Malformed)?;
        let name =
            body.get(cursor..cursor.checked_add(length).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
        cursor += length;
        if name != b"linking" {
            continue;
        }
        leb(body, &mut cursor).ok_or(Failure::Malformed)?;
        while cursor < body.len() {
            let kind = *body.get(cursor).ok_or(Failure::Malformed)?;
            cursor += 1;
            let size = leb(body, &mut cursor).ok_or(Failure::Malformed)?;
            let sub =
                body.get(cursor..cursor.checked_add(size).ok_or(Failure::DoesNotFit)?).ok_or(Failure::Malformed)?;
            cursor += size;
            let mut inner = 0;
            match kind {
                // WASM_SEGMENT_INFO: each segment's name, alignment and flags.
                5 => {
                    for _ in 0..leb(sub, &mut inner).ok_or(Failure::Malformed)? {
                        let length = leb(sub, &mut inner).ok_or(Failure::Malformed)?;
                        let name = sub
                            .get(inner..inner.checked_add(length).ok_or(Failure::DoesNotFit)?)
                            .ok_or(Failure::Malformed)?;
                        inner += length;
                        leb(sub, &mut inner).ok_or(Failure::Malformed)?;
                        leb(sub, &mut inner).ok_or(Failure::Malformed)?;
                        if is_c_identifier(name) {
                            keys.insert(name.to_vec());
                        }
                    }
                }
                // WASM_INIT_FUNCS
                6 if leb(sub, &mut inner).ok_or(Failure::Malformed)? != 0 => {
                    keys.insert(b".init_array".to_vec());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// An unsigned LEB128 number at `*at`, which moves past it.
fn leb(bytes: &[u8], at: &mut usize) -> Option<usize> {
    let mut value = 0usize;
    for shift in (0..64).step_by(7) {
        let byte = *bytes.get(*at)?;
        *at += 1;
        value |= usize::from(byte & 0x7f).checked_shl(shift)?;
        if byte & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}
