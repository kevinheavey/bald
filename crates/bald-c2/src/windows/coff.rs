//! Preserve section, symbol and auxiliary indices verbatim. Both CodeView
//! and relocations refer to them. Use explicit little-endian field offsets
//! rather than casting potentially unaligned COFF records to Rust types.
use super::{Interface, Ptr};
use anyhow::{Context, Result, bail, ensure};
const HEADER: usize = 40;

fn put(bytes: &mut [u8], at: usize, n: u32) {
    bytes[at..at + 4].copy_from_slice(&n.to_le_bytes());
}
fn short(bytes: &mut [u8], at: usize, n: u16) {
    bytes[at..at + 2].copy_from_slice(&n.to_le_bytes());
}
// Keep the indexed section interface alive, never a borrowed C2 span.
// This lets us size the entire object before copying any section payload.
struct Section {
    handle: Interface,
    raw: usize,
    aux_size: u32,
    directives: bool,
    comdat: bool,
    relocations: usize,
}

fn append(section: Ptr, slot: usize, bytes: &mut Vec<u8>, expected: usize) -> Result<()> {
    if expected == 0 {
        return Ok(());
    }
    section.get(slot)?.bytes(|data| {
        ensure!(data.len() == expected, "unexpected section or relocation size");
        bytes.extend_from_slice(data);
        Ok(())
    })?
}

pub(super) enum Directives<'a> {
    Append(&'a [u8]),
    Separate(&'a [u8]),
}

pub(super) fn write(
    image: Ptr,
    machine: u16,
    options: Directives<'_>,
    timestamp: u32,
    omit_types: bool,
    owners: &mut bald_c2_symbols::owners::Owners,
) -> Result<Vec<u8>> {
    let count = image.value(4)?;
    let symbols = image.value(7)?;
    // CVTCIL leaves the input directives with the module. Append a
    // section at the end so all compiler section numbers stay valid.
    let (directives, separate) = match options {
        Directives::Append(d) => (d, &[][..]),
        Directives::Separate(d) => (&[][..], d),
    };
    let section_count = count.checked_add(u32::from(!separate.is_empty())).context("too many C2 sections")?;
    let big = section_count > 0xfeff;
    let header = if big { 56 } else { 20 };
    let start = header + HEADER * section_count as usize;
    let width = if big { 20 } else { 18 };
    // Provisional offsets for the fast path. Reposition all payloads
    // before emitting any bytes if the symbol table would overflow.
    let mut offset = start;
    let symbol_bytes = symbols as usize * width;
    u32::try_from(start)?;
    let mut headers = vec![0; start];
    let mut sections = Vec::with_capacity(count as usize);
    // Section names and symbol names share one length-prefixed table.
    let mut strings = vec![0; 4];
    let mut added = false;
    for i in 0..count {
        let handle = image.indexed(10, i + 1)?;
        let s = *handle;
        let mut section = Section { handle, raw: 0, aux_size: 0, directives: false, comdat: false, relocations: 0 };
        let at = header + i as usize * HEADER;
        let is_directive = s.get(14)?.bytes(|data| {
            let name = super::trim(data);
            if name.len() <= 8 {
                headers[at..at + name.len()].copy_from_slice(name);
            } else {
                let field = bald_coff_types::sections::long_section_name(strings.len());
                headers[at..at + field.len()].copy_from_slice(&field);
                strings.extend_from_slice(name);
                strings.push(0);
            }
            name == b".drectve"
        })?;
        let flags = s.value(4)?;
        section.comdat = flags & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0;
        put(&mut headers, at + 36, flags);
        let mut size = s.value(3)?;
        let n = s.value(6)?;
        // LINK leaves the .debug$T or .debug$P slot and original auxiliary size
        // intact but writes no payload in a release incremental object.
        // C2's copier still uses the section numbering and .debug$S.
        if omit_types && n == 0 && matches!(&headers[at..at + 8], b".debug$T" | b".debug$P") {
            section.aux_size = size;
            size = 0;
        }
        if flags & 0x80 == 0 {
            section.raw = size as usize;
            if !added && is_directive {
                section.directives = true;
                size = u32::try_from(section.raw + directives.len())?;
                added = true;
            }
            if size != 0 {
                put(&mut headers, at + 20, offset as u32);
                offset += size as usize;
            }
        }
        put(&mut headers, at + 16, size);
        section.aux_size = section.aux_size.max(size);
        if n != 0 {
            put(&mut headers, at + 24, offset as u32);
            short(&mut headers, at + 32, n.min(65535) as u16);
            section.relocations = n as usize * 10;
            offset += section.relocations;
        }
        sections.push(section);
    }
    ensure!(added || directives.is_empty(), "missing directive section");
    if !separate.is_empty() {
        let at = start - HEADER;
        headers[at..at + 8].copy_from_slice(b".drectve");
        put(&mut headers, at + 16, u32::try_from(separate.len())?);
        put(&mut headers, at + 20, offset as u32);
        put(&mut headers, at + 36, 0x0010_0a00);
        offset += separate.len();
    }

    put(&mut headers, if big { 8 } else { 4 }, timestamp);
    if big {
        short(&mut headers, 2, 0xffff);
        short(&mut headers, 4, 2);
        short(&mut headers, 6, machine);
        headers[12..28].copy_from_slice(&[
            0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
        ]);
        put(&mut headers, 44, section_count);
        put(&mut headers, 52, symbols);
    } else {
        short(&mut headers, 0, machine);
        short(&mut headers, 2, section_count as u16);
        put(&mut headers, 12, symbols);
    }
    let records = image.get(13)?;
    let mut symtab = Vec::with_capacity(symbol_bytes);
    let mut i = 0;
    while i < symbols {
        let symbol = records.indexed(4, i)?;
        let mut rec = [0; 20];
        let storage = symbol.value(6)? as u8;
        let aux = symbol.value(3)?;
        let section = symbol.value(4)?;
        ensure!(section <= count || section >= u32::MAX - 1, "invalid COFF symbol section");
        symbol.get(8)?.bytes(|data| {
            let name = super::trim(data);
            if owners.active()
                && aux == 0
                && matches!(storage, 2 | 3)
                && (1..=count).contains(&section)
                && sections[section as usize - 1].comdat
            {
                owners.comdat(section, storage == 3, name);
            }
            let prefix = rec.first_chunk_mut::<18>().unwrap();
            bald_coff_types::symbol_encoding::write_name(prefix, &mut strings, name)?;
            Ok::<_, anyhow::Error>(())
        })??;
        let value = symbol.value(11)?;
        let storage = bald_coff_types::layout::storage_class(storage, section, value, aux);
        put(&mut rec, 8, value);
        put(&mut rec, 12, section);
        short(&mut rec, width - 4, symbol.value(10)? as u16);
        rec[width - 2] = storage;
        ensure!(aux <= 1 && aux < symbols - i, "unsupported C2 auxiliary count {aux} for COFF class {storage}");
        rec[width - 1] = aux as u8;
        symtab.extend_from_slice(&rec[..width]);
        if aux != 0 {
            let items = symbol.get(12)?;
            let Some(extra) = items.next()? else { bail!("missing auxiliary symbol") };
            let mut record = [0; 20];
            if matches!(storage, 3 | 104) && section != 0 && section <= count {
                let at = header + (section - 1) as usize * HEADER;
                put(&mut record, 0, sections[section as usize - 1].aux_size);
                record[4..6].copy_from_slice(&headers[at + 32..at + 34]);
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
                bail!("unsupported C2 auxiliary symbol class {storage}, use Microsoft LINK for this input");
            }
            symtab.extend_from_slice(&record[..width]);
        }
        i += 1 + aux;
    }
    let size = u32::try_from(strings.len())?;
    put(&mut strings, 0, size);
    bald_coff_types::layout::emit(
        &mut headers,
        header,
        offset,
        [&symtab, &strings],
        || {
            let mut blocks: Vec<_> = sections
                .iter()
                .map(|s| [s.raw + if s.directives { directives.len() } else { 0 }, s.relocations])
                .collect();
            if !separate.is_empty() {
                blocks.push([separate.len(), 0]);
            }
            blocks
        },
        |i, rel, bytes| {
            if let Some(s) = sections.get(i) {
                if rel {
                    return append(*s.handle, 12, bytes, s.relocations);
                }
                append(*s.handle, 9, bytes, s.raw)?;
                if s.directives {
                    bytes.extend_from_slice(directives);
                }
            } else if !rel {
                bytes.extend_from_slice(separate);
            }
            Ok(())
        },
    )
}
