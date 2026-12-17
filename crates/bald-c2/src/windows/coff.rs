//! Preserve section, symbol and auxiliary indices verbatim. Both CodeView
//! and relocations refer to them. Use explicit little-endian field offsets
//! rather than casting potentially unaligned COFF records to Rust types.
use super::Ptr;
use anyhow::{Result, bail, ensure};
const HEADER: usize = 40;

fn put(bytes: &mut [u8], at: usize, n: u32) {
    bytes[at..at + 4].copy_from_slice(&n.to_le_bytes());
}
fn short(bytes: &mut [u8], at: usize, n: u16) {
    bytes[at..at + 2].copy_from_slice(&n.to_le_bytes());
}
fn append(section: Ptr, slot: usize, bytes: &mut Vec<u8>, expected: usize) -> Result<u32> {
    let start = u32::try_from(bytes.len())?;
    section.get(slot)?.bytes(|data| {
        ensure!(data.len() == expected, "unexpected section or relocation size");
        bytes.extend_from_slice(data);
        Ok::<_, anyhow::Error>(())
    })??;
    Ok(start)
}

pub(super) fn write(image: Ptr, machine: u16, directives: &[u8]) -> Result<Vec<u8>> {
    let count = image.value(4)?;
    let symbols = image.value(7)?;
    let big = count > 0xfeff;
    let header = if big { 56 } else { 20 };
    let start = header + HEADER * count as usize;
    ensure!(u32::try_from(start).is_ok(), "too many COFF sections");
    let mut bytes = vec![0; start];
    // Section names and symbol names share one length-prefixed table.
    let mut strings = vec![0; 4];
    let mut added = false;
    for i in 0..count {
        let s = image.indexed(10, i + 1)?;
        let name = s.name(14)?;
        let at = header + i as usize * HEADER;
        if name.len() <= 8 {
            bytes[at..at + name.len()].copy_from_slice(&name);
        } else {
            let field = bald_coff_types::sections::long_section_name(strings.len());
            bytes[at..at + field.len()].copy_from_slice(&field);
            strings.extend_from_slice(&name);
            strings.push(0);
        }
        let flags = s.value(4)?;
        put(&mut bytes, at + 36, flags);
        let mut size = s.value(3)?;
        if flags & 0x80 == 0 {
            let pos = u32::try_from(bytes.len())?;
            if size != 0 {
                append(s, 9, &mut bytes, size as usize)?;
            }
            if !added && &*name == b".drectve" {
                bytes.extend_from_slice(directives);
                size = u32::try_from(bytes.len())? - pos;
                added = true;
            }
            if size != 0 {
                put(&mut bytes, at + 20, pos);
            }
        }
        put(&mut bytes, at + 16, size);
        let n = s.value(6)?;
        if n != 0 {
            let pos = append(s, 12, &mut bytes, n as usize * 10)?;
            put(&mut bytes, at + 24, pos);
            short(&mut bytes, at + 32, n.min(65535) as u16);
        }
        s.release();
    }
    ensure!(added || directives.is_empty(), "missing directive section");
    let table = u32::try_from(bytes.len())?;
    if big {
        short(&mut bytes, 2, 0xffff);
        short(&mut bytes, 4, 2);
        short(&mut bytes, 6, machine);
        bytes[12..28].copy_from_slice(&[
            0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
        ]);
        put(&mut bytes, 44, count);
        put(&mut bytes, 48, table);
        put(&mut bytes, 52, symbols);
    } else {
        short(&mut bytes, 0, machine);
        short(&mut bytes, 2, count as u16);
        put(&mut bytes, 8, table);
        put(&mut bytes, 12, symbols);
    }
    let records = image.get(13)?;
    let width = if big { 20 } else { 18 };
    let mut i = 0;
    while i < symbols {
        let symbol = records.indexed(4, i)?;
        let mut rec = [0; 20];
        let name = symbol.name(8)?;
        if name.len() <= 8 {
            rec[..name.len()].copy_from_slice(&name);
        } else {
            put(&mut rec, 4, u32::try_from(strings.len())?);
            strings.extend_from_slice(&name);
            strings.push(0);
        }
        let storage = symbol.value(6)? as u8;
        let section = symbol.value(4)?;
        ensure!(section <= count || section >= u32::MAX - 1, "invalid COFF symbol section");
        put(&mut rec, 8, symbol.value(11)?);
        put(&mut rec, 12, section);
        short(&mut rec, width - 4, symbol.value(10)? as u16);
        rec[width - 2] = storage;
        let aux = symbol.value(3)?;
        ensure!(aux <= 1 && aux < symbols - i, "unsupported auxiliary count");
        rec[width - 1] = aux as u8;
        bytes.extend_from_slice(&rec[..width]);
        if aux != 0 {
            let items = symbol.get(12)?;
            let Some(extra) = items.next()? else { bail!("missing auxiliary symbol") };
            let mut record = [0; 20];
            if storage == 3 && section != 0 && section <= count {
                let at = header + (section - 1) as usize * HEADER;
                record[..4].copy_from_slice(&bytes[at + 16..at + 20]);
                record[4..6].copy_from_slice(&bytes[at + 32..at + 34]);
                put(&mut record, 8, extra.value(8)?);
                let associated = extra.value(9)?;
                short(&mut record, 12, associated as u16);
                short(&mut record, 16, (associated >> 16) as u16);
                record[14] = extra.value(10)? as u8;
                ensure!(record[14] != 5 || (1..=count).contains(&associated), "invalid associative COMDAT");
            } else if storage == 105 {
                put(&mut record, 0, extra.value(11)?);
                put(&mut record, 4, extra.value(14)?);
            } else {
                bail!("unsupported auxiliary symbol class");
            }
            bytes.extend_from_slice(&record[..width]);
            extra.release();
            items.release();
        }
        i += 1 + aux;
        symbol.release();
    }
    records.release();
    let size = u32::try_from(strings.len())?;
    put(&mut strings, 0, size);
    bytes.extend(strings);
    u32::try_from(bytes.len())?;
    Ok(bytes)
}
