//! Serialization of a generated C2 contribution. A normal link still
//! produces one COFF object with no intermediate payload allocations.
use anyhow::{Context, Result, ensure};
use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SCN_LNK_REMOVE, IMAGE_SCN_MEM_EXECUTE};

pub mod auxiliary;

const END: &[u8; 8] = b"BC2PART1";
const MAX: usize = u32::MAX as usize;

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
fn put(bytes: &mut [u8], at: usize, n: usize) -> Result<()> {
    bytes[at..at + 4].copy_from_slice(&u32::try_from(n)?.to_le_bytes());
    Ok(())
}

/// The original object stays first, including all COMDATs, directives,
/// address-sensitive code and relocations. Large ordinary data sections
/// can live in separate objects on a full release link.
pub fn emit(
    headers: &mut [u8],
    header: usize,
    offset: usize,
    tables: [&[u8]; 2],
    blocks: impl FnOnce() -> Vec<[usize; 2]>,
    append: impl FnMut(usize, bool, &mut Vec<u8>) -> Result<()>,
    partition: bool,
) -> Result<Vec<u8>> {
    if offset <= MAX || !partition {
        return bald_coff_types::layout::emit(headers, header, offset, tables, blocks, append);
    }
    let sizes = blocks();
    let total = tables.iter().try_fold(offset, |n, t| n.checked_add(t.len())).context("COFF length overflow")?;
    if total - sizes.iter().flatten().max().copied().unwrap_or(0) <= MAX {
        return bald_coff_types::layout::emit(headers, header, offset, tables, || sizes, append);
    }
    split(headers, header, &sizes, tables, append, MAX)
}

fn section(record: &[u8], big: bool) -> usize {
    if big { word(record, 12) as usize } else { u16::from_le_bytes(record[12..14].try_into().unwrap()) as usize }
}

// Only detach data whose public symbols can become ordinary undefined
// references in the first object. A local relocation cannot change objects.
// Preserve symbol indices there, including for weak fallback records.
fn split(
    headers: &mut [u8],
    header: usize,
    blocks: &[[usize; 2]],
    [symbols, strings]: [&[u8]; 2],
    mut append: impl FnMut(usize, bool, &mut Vec<u8>) -> Result<()>,
    limit: usize,
) -> Result<Vec<u8>> {
    ensure!(matches!(header, 20 | 56) && headers.len() == header + blocks.len() * 40, "invalid generated headers");
    let big = header == 56;
    let width = if big { 20 } else { 18 };
    let mut data = vec![false; blocks.len()];
    let mut remaining = headers.len();
    for (i, [raw, rel]) in blocks.iter().copied().enumerate() {
        remaining = remaining.checked_add(raw).and_then(|n| n.checked_add(rel)).context("COFF length overflow")?;
        let h = &headers[header + i * 40..];
        let flags = word(h, 36);
        let base = h[..8].split(|&b| b == 0 || b == b'$').next().unwrap();
        data[i] = raw != 0
            && rel == 0
            && flags & (IMAGE_SCN_LNK_COMDAT | IMAGE_SCN_MEM_EXECUTE) == 0
            && matches!(base, b".data" | b".rdata")
            && word(h, 16) as usize == raw;
    }
    let mut by_section = vec![Vec::new(); blocks.len()];
    let mut pos = 0;
    while pos < symbols.len() {
        let primary = symbols.get(pos..pos + width).context("short COFF symbol")?;
        let n = section(primary, big);
        let aux = primary[width - 1] as usize;
        let end = pos + (aux + 1) * width;
        ensure!(end <= symbols.len(), "truncated COFF auxiliary records");
        if (1..=blocks.len()).contains(&n) {
            let class = primary[width - 2];
            if class == 2 && aux == 0 {
                by_section[n - 1].push(pos);
            } else if matches!(class, 3 | 104) && aux == 1 {
                let record = &symbols[pos + width..end];
                if record[14] == 5 {
                    let parent = u16::from_le_bytes(record[12..14].try_into().unwrap()) as usize
                        | ((u16::from_le_bytes(record[16..18].try_into().unwrap()) as usize) << 16);
                    if (1..=data.len()).contains(&parent) {
                        data[parent - 1] = false;
                    }
                }
            } else {
                data[n - 1] = false;
            }
        }
        pos = end;
    }
    // Take suffixes of each data family. Never move a contribution
    // past another of the same name or across a COMDAT of that family.
    let mut blocked = std::collections::HashSet::new();
    let mut extra = Vec::new();
    let mut moved = vec![false; blocks.len()];
    for i in (0..blocks.len()).rev() {
        if remaining <= limit {
            break;
        }
        let name: [u8; 8] = headers[header + i * 40..][..8].try_into()?;
        if !data[i] {
            blocked.insert(name);
            continue;
        }
        if !blocked.contains(&name) {
            extra.push(i);
            moved[i] = true;
            remaining -= blocks[i][0];
        }
    }
    ensure!(remaining <= limit, "COFF offsets exceed 32 bits in an inseparable contribution");
    extra.reverse();
    let mut sym = symbols.to_vec();
    let mut sections = Vec::new();
    for &i in &extra {
        let h = &mut headers[header + i * 40..][..40];
        sections.push(<[u8; 40]>::try_from(&h[..])?);
        h.fill(0);
        h[..5].copy_from_slice(b".omit");
        h[36..].copy_from_slice(&IMAGE_SCN_LNK_REMOVE.to_le_bytes());
        for &p in &by_section[i] {
            sym[p + 8..p + width - 4].fill(0);
        }
    }
    let mut start = headers.len();
    for (i, sizes) in blocks.iter().enumerate() {
        if !moved[i] {
            for (j, &n) in sizes.iter().enumerate() {
                if n == 0 {
                    continue;
                }
                put(headers, header + i * 40 + 20 + 4 * j, start)?;
                start += n;
            }
        }
    }
    let pointer = if big { 48 } else { 8 };
    put(headers, pointer, start)?;
    let mut capacity = start + sym.len() + strings.len() + 20;
    for &i in &extra {
        capacity = capacity
            .checked_add(68 + by_section[i].len() * 18 + strings.len() + blocks[i][0])
            .context("partition length overflow")?;
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(capacity)?;
    bytes.extend_from_slice(headers);
    for (i, sizes) in blocks.iter().enumerate() {
        if moved[i] {
            continue;
        }
        for (j, &size) in sizes.iter().enumerate() {
            if size == 0 {
                continue;
            }
            let at = bytes.len();
            append(i, j == 1, &mut bytes)?;
            ensure!(bytes.len() - at == size, "invalid C2 block size");
            if j == 1 {
                let flags = word(headers, header + i * 40 + 36);
                let skip = usize::from(flags & 0x0100_0000 != 0);
                for r in bytes[at..].as_chunks::<10>().0.iter().skip(skip) {
                    let p = word(r, 4) as usize * width;
                    let record = symbols.get(p..p + width).context("bad COFF relocation symbol")?;
                    let n = section(record, big);
                    ensure!(
                        n == 0 || moved.get(n - 1) != Some(&true) || record[width - 2] == 2,
                        "local relocation crosses generated objects"
                    );
                }
            }
        }
    }
    bytes.extend_from_slice(&sym);
    bytes.extend_from_slice(strings);
    let mut ends = vec![bytes.len()];
    for (&i, h) in extra.iter().zip(sections) {
        let at = bytes.len();
        let count = by_section[i].len();
        let raw = 60 + count * 18 + strings.len();
        let mut head = [0; 60];
        head[..2].copy_from_slice(&headers[if big { 6 } else { 0 }..][..2]);
        head[2] = 1;
        head[4..8].copy_from_slice(&headers[if big { 8 } else { 4 }..][..4]);
        put(&mut head, 8, 60)?;
        put(&mut head, 12, count)?;
        head[20..].copy_from_slice(&h);
        put(&mut head, 40, raw)?;
        bytes.extend_from_slice(&head);
        for &p in &by_section[i] {
            let mut r = [0; 18];
            r[..12].copy_from_slice(&symbols[p..p + 12]);
            r[12] = 1;
            r[14..].copy_from_slice(&symbols[p + width - 4..p + width]);
            bytes.extend_from_slice(&r);
        }
        bytes.extend_from_slice(strings);
        append(i, false, &mut bytes)?;
        ensure!(bytes.len() - at == raw + blocks[i][0], "invalid C2 data size");
        ends.push(bytes.len());
    }
    let count = u32::try_from(ends.len())?;
    for end in ends {
        bytes.extend_from_slice(&(end as u64).to_le_bytes());
    }
    bytes.extend_from_slice(&count.to_le_bytes());
    bytes.extend_from_slice(END);
    Ok(bytes)
}

/// Decode only the private worker output. Each returned slice is a
/// self-contained COFF object. User-provided inputs never use this footer.
pub fn parts(bytes: &[u8]) -> Result<Option<Vec<&[u8]>>> {
    if !bytes.ends_with(END) {
        return Ok(None);
    }
    let n = bytes.len().checked_sub(12).context("truncated C2 footer")?;
    let count = word(bytes, n) as usize;
    let table = n.checked_sub(count.checked_mul(8).context("invalid part count")?).context("invalid C2 directory")?;
    ensure!(count >= 2, "invalid C2 part count");
    let mut out = Vec::new();
    let mut at = 0;
    for end in bytes[table..n].as_chunks::<8>().0 {
        let end = usize::try_from(u64::from_le_bytes(*end))?;
        ensure!(end <= table && end >= at + 20, "invalid C2 object boundary");
        out.push(&bytes[at..end]);
        at = end;
    }
    ensure!(at == table, "incomplete C2 parts");
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Artificial limit makes all the partition checks cheap on every host.
    fn small(header: usize, class: u8, flags: u32) -> Result<Vec<u8>> {
        let mut h = vec![0; header + 80];
        let big = header == 56;
        let width = if big { 20 } else { 18 };
        put(&mut h, if big { 52 } else { 12 }, 1)?;
        h[header..header + 5].copy_from_slice(b".text");
        h[header + 40..header + 45].copy_from_slice(b".data");
        put(&mut h, header + 56, 8)?;
        put(&mut h, header + 76, flags as usize)?;
        let mut syms = vec![0; width * 2];
        syms[12] = 2;
        syms[width - 2] = class;
        let bytes = if class == 3 {
            syms[width - 1] = 1;
            width * 2
        } else {
            width
        };
        split(
            &mut h,
            header,
            &[[8, 10], [8, 0]],
            [&syms[..bytes], &4u32.to_le_bytes()],
            |_, rel, out| {
                out.resize(out.len() + if rel { 10 } else { 8 }, 0);
                Ok(())
            },
            header + 98,
        )
    }

    #[test]
    fn public_data_is_separate_and_directories_are_checked() {
        for header in [20, 56] {
            let mut data = small(header, 2, 0).unwrap();
            let objects = parts(&data).unwrap().unwrap();
            assert_eq!(objects.len(), 2);
            assert_eq!(objects[0][header + 98 + 12], 0);
            assert_eq!(objects[1][60 + 12], 1);
            assert_eq!(word(objects[1], 40), 82);
            let table = data.len() - 28;
            data[table..table + 8].fill(0xff);
            assert!(parts(&data).is_err());
        }
        assert!(parts(END).is_err());
        assert!(parts(b"single").unwrap().is_none());
    }

    #[test]
    fn collected_and_local_data_are_never_detached_as_public() {
        assert!(small(20, 2, IMAGE_SCN_LNK_COMDAT).is_err());
        assert!(small(20, 2, IMAGE_SCN_MEM_EXECUTE).is_err());
        assert!(small(20, 3, 0).unwrap_err().to_string().contains("local relocation"));
    }
}
