use crate::types::{u16_at, u32_at};
use crate::{Contribution, push16, push32};
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

pub fn headers(image: &[u8]) -> Result<Vec<u8>> {
    if image.is_empty() {
        return Ok(vec![]);
    }
    ensure!(image.get(..2) == Some(b"MZ"), "invalid PDB image DOS header");
    let pe = u32_at(image, 0x3c)? as usize;
    ensure!(image.get(pe..pe + 4) == Some(b"PE\0\0"), "invalid PDB image signature");
    let count = u16_at(image, pe + 6)? as usize;
    let start = pe + 24 + u16_at(image, pe + 20)? as usize;
    Ok(image.get(start..start + count * 40).context("truncated PDB image sections")?.to_vec())
}

pub fn contribution(c: &Contribution) -> [u8; 28] {
    let mut out = [0; 28];
    Le::put_at::<u16>(&mut out, 0, c.section);
    Le::put_at::<u32>(&mut out, 4, c.offset);
    Le::put_at::<u32>(&mut out, 8, c.size);
    Le::put_at::<u32>(&mut out, 12, c.characteristics);
    Le::put_at::<u16>(&mut out, 16, c.module);
    Le::put_at::<u32>(&mut out, 20, c.data_crc);
    out
}
/// The DBI's section contribution substream of `inputs` and then `linker`, and
/// its order: the index in both of each record it holds.
pub fn contributions(
    par: &bald_par::Par,
    inputs: &[Contribution],
    linker: &[Contribution],
    headers: &[u8],
    modules: usize,
) -> Result<(Vec<u8>, Vec<u32>)> {
    let count = inputs.len() + linker.len();
    let at = |i: u32| inputs.get(i as usize).unwrap_or_else(|| &linker[i as usize - inputs.len()]);
    if count == 0 {
        return Ok((vec![], vec![]));
    }
    let mut order: Vec<u32> =
        (0..u32::try_from(count).map_err(|e| int_context(e, "too many PDB contributions"))?).collect();
    // Empty contributions precede the sized one at their offset, as in
    // lld-link: DIA's binary search steps right past an empty entry, so one
    // after the sized entry hides that entry's module from address lookup.
    par.sort_by_key(&mut order, |&i| {
        let c = at(i);
        (c.section, c.offset, c.size != 0, c.module)
    });
    let size =
        count.checked_mul(28).and_then(|size| size.checked_add(4)).context("PDB contribution stream size overflow")?;
    let mut out = vec![0; size];
    Le::put_at::<u32>(&mut out, 0, 0xeffe0000 + 19970605);
    par.chunks_mut(&mut out[4..], 28).zip(&order).with_min_len(1024).try_for_each(|(slot, &i)| {
        let c = at(i);
        ensure!((c.module as usize) < modules, "invalid PDB contribution module");
        ensure!(c.section != 0 && c.section as usize <= headers.len() / 40, "invalid PDB contribution section");
        let length = u32_at(headers, (c.section as usize - 1) * 40 + 8)?;
        ensure!(c.offset.checked_add(c.size).is_some_and(|end| end <= length), "PDB contribution exceeds section");
        ensure!(
            c.offset <= i32::MAX as u32 && c.size <= i32::MAX as u32,
            "PDB contribution exceeds signed 32-bit range"
        );
        slot.copy_from_slice(&contribution(c));
        Ok(())
    })?;
    Ok((out, order))
}
pub fn map(headers: &[u8]) -> Result<Vec<u8>> {
    if headers.is_empty() {
        return Ok(vec![]);
    }
    let count = u16::try_from(headers.len() / 40 + 1)?;
    let mut out = Vec::new();
    push16(&mut out, count);
    push16(&mut out, count);
    for i in 0..count as usize {
        let (flags, size) = if i == headers.len() / 40 {
            (0x208, u32::MAX)
        } else {
            let chars = u32_at(headers, i * 40 + 36)?;
            let mut flags = 0x100;
            if chars & 0x40000000 != 0 {
                flags |= 1;
            }
            if chars & 0x80000000 != 0 {
                flags |= 2;
            }
            if chars & 0x20000000 != 0 {
                flags |= 4;
            }
            if chars & 0x20000 == 0 {
                flags |= 8;
            }
            (flags, u32_at(headers, i * 40 + 8)?)
        };
        push16(&mut out, flags);
        push16(&mut out, 0);
        push16(&mut out, 0);
        push16(&mut out, (i + 1) as u16);
        push16(&mut out, u16::MAX);
        push16(&mut out, u16::MAX);
        push32(&mut out, 0);
        push32(&mut out, size);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn contribution_bounds_and_header_truncation_are_rejected() {
        let mut headers = vec![0; 40];
        Le::put_at::<u32>(&mut headers, 8, 32);
        let valid =
            Contribution { module: 0, section: 1, offset: 16, size: 16, characteristics: 0x60000020, data_crc: 0 };
        assert_eq!(
            bald_test_support_par::par(|par| contributions(par, &[valid], &[], &headers, 1)).unwrap().0.len(),
            32
        );
        for bad in [
            Contribution { module: 1, ..valid },
            Contribution { section: 0, ..valid },
            Contribution { offset: 17, ..valid },
            Contribution { size: u32::MAX, ..valid },
        ] {
            assert!(bald_test_support_par::par(|par| contributions(par, &[], &[bad], &headers, 1)).is_err());
        }
        assert!(super::headers(b"MZ").is_err());
        let mut image = vec![0; 128];
        image[..2].copy_from_slice(b"MZ");
        Le::put_at::<u32>(&mut image, 0x3c, 64);
        image[64..68].copy_from_slice(b"PE\0\0");
        Le::put_at::<u16>(&mut image, 70, 2);
        assert!(super::headers(&image).is_err());
    }
}
