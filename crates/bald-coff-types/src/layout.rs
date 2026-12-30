//! COFF pointers describe starts, not ends. When the symbol table
//! would start past 4 GiB, move a single payload behind the string
//! table. All other file offsets must still fit. Section numbers,
//! auxiliary references and the order of symbols never change.
use anyhow::{Context, Result, ensure};

#[derive(Clone, Copy)]
struct Tail {
    pub section: usize,
    pub relocations: bool,
}

/// Called only for oversized objects. Blocks are (raw bytes, relocation
/// bytes) including any directive suffix and relocation overflow record.
fn reposition(headers: &mut [u8], header_size: usize, blocks: &[[usize; 2]], tables: usize) -> Result<(u32, Tail)> {
    let sizes = blocks.iter().flatten().copied().enumerate();
    let (last, size) = sizes.max_by_key(|&(_, len)| len).context("missing COFF sections")?;
    let start = headers.len();
    ensure!(headers.get(header_size..).map(<[u8]>::len) == blocks.len().checked_mul(40), "invalid COFF headers");
    let table = blocks
        .iter()
        .flatten()
        .enumerate()
        .filter(|&(i, _)| i != last)
        .try_fold(start, |n, (_, len)| n.checked_add(*len))
        .context("COFF size overflow")?;
    let tail = table.checked_add(tables).context("COFF table size overflow")?;
    ensure!(
        size > 0 && u32::try_from(tail).is_ok(),
        "COFF file offsets exceed 32 bits even with the largest payload last"
    );
    let mut next = start;
    for (i, &len) in blocks.iter().flatten().enumerate() {
        if len == 0 {
            continue;
        }
        let at = header_size + 40 * (i / 2) + 20 + 4 * (i % 2);
        let offset = if i == last {
            tail
        } else {
            let offset = next;
            next += len;
            offset
        };
        headers[at..at + 4].copy_from_slice(&u32::try_from(offset)?.to_le_bytes());
    }
    Ok((u32::try_from(table)?, Tail { section: last / 2, relocations: last % 2 != 0 }))
}

/// Append raw and relocation bytes exactly once. Keep the ordinary
/// layout allocation-free until reserving the complete output vector.
pub fn emit(
    headers: &mut [u8],
    header: usize,
    offset: usize,
    tables: [&[u8]; 2],
    blocks: impl FnOnce() -> Vec<[usize; 2]>,
    mut append: impl FnMut(usize, bool, &mut Vec<u8>) -> Result<()>,
) -> Result<Vec<u8>> {
    ensure!(
        matches!(header, 20 | 56) && headers.len() >= header && (headers.len() - header).is_multiple_of(40),
        "invalid COFF headers"
    );
    let count = (headers.len() - header) / 40;
    let total = tables.iter().try_fold(offset, |n, t| n.checked_add(t.len())).context("COFF length overflow")?;
    let (table, tail) = if let Ok(table) = u32::try_from(offset) {
        (table, None)
    } else {
        let (at, last) = reposition(headers, header, &blocks(), total - offset)?;
        (at, Some(last))
    };
    let at = if header == 56 { 48 } else { 8 };
    headers[at..at + 4].copy_from_slice(&table.to_le_bytes());
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(total)?;
    bytes.extend_from_slice(headers);
    for i in 0..count {
        for rel in [false, true] {
            if !tail.is_some_and(|t| t.section == i && t.relocations == rel) {
                append(i, rel, &mut bytes)?;
            }
        }
    }
    ensure!(bytes.len() == table as usize, "inconsistent COFF section lengths");
    for table in tables {
        bytes.extend_from_slice(table);
    }
    if let Some(t) = tail {
        append(t.section, t.relocations, &mut bytes)?;
    }
    ensure!(bytes.len() == total, "inconsistent COFF layout");
    Ok(bytes)
}

/// Normalize the legacy external/undefined form of weak externals.
/// Do not reinterpret a function definition with an auxiliary record.
pub fn storage_class(storage: u8, section: u32, value: u32, aux: u32) -> u8 {
    if storage == crate::IMAGE_SYM_CLASS_EXTERNAL && section == 0 && value == 0 && aux == 1 {
        crate::IMAGE_SYM_CLASS_WEAK_EXTERNAL
    } else {
        storage
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    #[test]
    fn ordinary_layout_does_not_allocate_a_block_table() {
        let bytes = emit(
            &mut [0; 60],
            20,
            62,
            [b"ab", b"cd"],
            || panic!(),
            |i, rel, out| {
                assert_eq!(i, 0);
                out.push(u8::from(rel));
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(&bytes[8..12], &62u32.to_le_bytes());
        assert_eq!(&bytes[60..], b"\x00\x01abcd");
    }
    #[test]
    fn oversized_payloads_keep_every_pointer_addressable() {
        let max = u32::MAX as usize;
        for h in [20, 56] {
            let mut data = vec![0; h + 80];
            let start = data.len();
            let read = |d: &[u8], at| u32::from_le_bytes(d[at..at + 4].try_into().unwrap()) as usize;
            for (blocks, reloc) in [([[max, 10], [16, 0]], false), ([[10, max], [16, 0]], true)] {
                let (table, tail) = reposition(&mut data, h, &blocks, 42).unwrap();
                assert_eq!(tail.section, 0);
                assert_eq!(tail.relocations, reloc);
                assert_eq!(table as usize, start + 26);
                assert_eq!(read(&data, h + if reloc { 24 } else { 20 }), start + 26 + 42);
                assert_eq!(read(&data, h + if reloc { 20 } else { 24 }), start);
                assert_eq!(read(&data, h + 60), start + 10);
                assert!(reposition(&mut data, h, &blocks, max - start - 25).is_err());
                assert!(reposition(&mut data, h, &blocks, max - start - 26).is_ok());
            }
            assert!(reposition(&mut data, h, &[[max, 0], [max, 0]], 4).is_err());
        }
    }
    #[test]
    fn only_undefined_externals_can_be_weak() {
        assert_eq!(storage_class(2, 0, 0, 1), 105);
        for (s, v, n) in [(1, 0, 1), (0, 1, 1), (0, 0, 0), (0, 0, 2)] {
            assert_eq!(storage_class(2, s, v, n), 2);
        }
    }
}
