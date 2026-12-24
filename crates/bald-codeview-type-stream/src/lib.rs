#![forbid(unsafe_code)]

//! A PDB's type stream and its hash stream, from merged records.

use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Records, cstring_end, u16_at, udt_name};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::{hash_string_v1, push32};
use rayon::prelude::*;

// PDB hashBufV8: reflected CRC32 with a zero initial accumulator, no final xor.
pub fn record_crc(bytes: &[u8]) -> u32 {
    bald_pdb_model::record_crc(bytes)
}

fn type_hash(bytes: &[u8]) -> Result<u32> {
    let kind = u16_at(bytes, 2)?;
    if matches!(kind, 0x1606 | 0x1607) {
        return Ok(hash_string_v1(bytes.get(4..8).context("truncated UDT source record")?));
    }
    let Some((name_start, options)) = udt_name(bytes, kind)? else {
        return Ok(record_crc(bytes));
    };
    let end = cstring_end(bytes, name_start)?;
    let name = &bytes[name_start..end - 1];
    let unique = options & 0x200 != 0;
    let anonymous = unique
        && [b"<unnamed-tag>".as_slice(), b"__unnamed"]
            .iter()
            .any(|n| name == *n || name.strip_suffix(*n).is_some_and(|p| p.ends_with(b"::")));
    if options & 0x80 == 0 && !anonymous {
        if options & 0x100 == 0 {
            return Ok(hash_string_v1(name));
        }
        if unique {
            return Ok(hash_string_v1(&bytes[end..cstring_end(bytes, end)? - 1]));
        }
    }
    Ok(record_crc(bytes))
}

/// A record's value in its type stream's hash stream.
pub fn hash_value(bytes: &[u8]) -> Result<u32> {
    Ok(type_hash(bytes)? % 0x3ffff)
}

pub fn stream(par: &bald_par::Par, records: Records, hash_stream: u16) -> Result<(Vec<u8>, Vec<u8>)> {
    stream_after(par, records, hash_stream, 0, &[])
}

/// A type stream, whole but for its hash stream's values.
pub struct Stream {
    records: Records,
    /// The hash stream's index of the records, after the values.
    offsets: Vec<u8>,
}

impl Stream {
    pub fn new(par: &bald_par::Par, records: Records, hash_stream: u16) -> Result<Self> {
        Self::after(par, records, hash_stream, 0, &[])
    }

    pub fn bytes(&self) -> &[u8] {
        &self.records.bytes
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.records.bytes
    }

    /// `new`, where the first `kept` records' offsets are `old_offsets`.
    fn after(
        par: &bald_par::Par,
        mut records: Records,
        hash_stream: u16,
        kept: usize,
        old_offsets: &[u8],
    ) -> Result<Self> {
        let mut offsets = if kept == 0 { Vec::new() } else { old_offsets.to_vec() };
        // The records that start or cross an 8 KiB page, found in parallel
        // among millions (serially, 65 ms of Chromium's link).
        let marks = par
            .into_iter(kept..records.len())
            .filter_map(|i| {
                let offset = records.offsets[i] - 56;
                let end = offset as usize + records.get(i).unwrap().len();
                (i == 0 || offset as usize / 8192 != end / 8192).then(|| u32::try_from(i).map(|i| (FIRST + i, offset)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (index, offset) in marks {
            push32(&mut offsets, index);
            push32(&mut offsets, offset);
        }
        let count = records.len();
        let out = &mut records.bytes;
        Le::put_at::<u32>(out, 0, 20040203);
        Le::put_at::<u32>(out, 4, 56);
        Le::put_at::<u32>(out, 8, FIRST);
        Le::put_at::<u32>(out, 12, FIRST.checked_add(u32::try_from(count)?).context("too many PDB types")?);
        let size = u32::try_from(out.len() - 56).map_err(|e| int_context(e, "PDB type stream exceeds 4 GiB"))?;
        Le::put_at::<u32>(out, 16, size);
        Le::put_at::<u16>(out, 20, hash_stream);
        Le::put_at::<u16>(out, 22, u16::MAX);
        Le::put_at::<u32>(out, 24, 4);
        Le::put_at::<u32>(out, 28, 0x3ffff);
        let hash_size = u32::try_from(count.checked_mul(4).context("PDB type hash stream overflow")?)?;
        Le::put_at::<u32>(out, 36, hash_size);
        Le::put_at::<u32>(out, 40, hash_size);
        Le::put_at::<u32>(out, 44, u32::try_from(offsets.len())?);
        Le::put_at::<u32>(out, 48, hash_size);
        Ok(Self { records, offsets })
    }

    /// The hash stream's bytes.
    pub fn hashes(&self, par: &bald_par::Par) -> Result<Vec<u8>> {
        self.hashes_after(par, &[])
    }

    /// `hashes`, where `old` are the first records' values.
    fn hashes_after(&self, par: &bald_par::Par, old: &[u8]) -> Result<Vec<u8>> {
        let (records, kept) = (&self.records, old.len() / 4);
        let mut hashes = vec![0; records.len().checked_mul(4).context("PDB type hash stream overflow")?];
        hashes[..kept * 4].copy_from_slice(old);
        // Hash values are independent once indices have been remapped. Write each
        // result to its fixed slot, preserving wire order and the earliest error.
        if let Some((_, error)) = par
            .chunks_mut(&mut hashes[kept * 4..], 4)
            .enumerate()
            .map(|(i, destination)| (i + kept, destination))
            .filter_map(|(i, destination)| match type_hash(records.get(i).unwrap()) {
                Ok(hash) => {
                    destination.copy_from_slice(&(hash % 0x3ffff).to_le_bytes());
                    None
                }
                Err(error) => Some((i, error)),
            })
            .min_by_key(|(i, _)| *i)
        {
            return Err(error);
        }
        hashes.extend_from_slice(&self.offsets);
        Ok(hashes)
    }
}

/// `stream` for records that only appended to the first `kept` of a type
/// stream whose hash stream (as `stream` writes it) was `old_hashes`: the
/// kept records' hash values and offsets carry over, and only the appended
/// ones are hashed.
pub fn stream_after(
    par: &bald_par::Par,
    records: Records,
    hash_stream: u16,
    kept: usize,
    old_hashes: &[u8],
) -> Result<(Vec<u8>, Vec<u8>)> {
    let old_offsets = old_hashes.get(kept * 4..).unwrap_or(&[]);
    let reusable = kept <= records.len()
        && old_hashes.len() >= kept * 4
        && old_offsets.len().is_multiple_of(8)
        && old_offsets.as_chunks::<8>().0.iter().all(|pair| Le::get_at::<u32>(pair, 0) < FIRST + kept as u32);
    let kept = if reusable { kept } else { 0 };
    let stream = Stream::after(par, records, hash_stream, kept, old_offsets)?;
    let hashes = stream.hashes_after(par, &old_hashes[..kept * 4])?;
    Ok((stream.into_bytes(), hashes))
}
