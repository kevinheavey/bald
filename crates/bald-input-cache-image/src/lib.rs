//! Where a cache file keeps what it has of each input, and the copy into the file.
//!
//! The entries come first, one for each input. Behind them are all paths, and then the tables
//! of one input after another. An entry says where its path and its tables are.
#![forbid(unsafe_code)]
use bald_failure::Failure;
use bald_input_cache_format::{CacheEntryRecord, CacheHeader};
use bald_input_cache_records::Record;

/// Where the tables of one input start, and how long the encoded ones are.
pub struct Row<T> {
    /// What the caller wants to encode there.
    pub plan: T,
    meta: usize,
    sig: usize,
    seclens: usize,
    gc: usize,
    gc_len: usize,
    mergescan: usize,
    mergescan_len: usize,
    patch: usize,
    patch_len: usize,
}

impl<T> Row<T> {
    /// Where the tables start.
    #[inline]
    pub fn tables(&self) -> usize {
        self.meta
    }

    /// How much there is to encode.
    #[inline]
    pub fn encoded(&self) -> usize {
        self.patch_len + self.mergescan_len
    }
}

/// The lengths of the tables that are encoded.
pub struct Encoded<T> {
    pub plan: T,
    pub gc: usize,
    pub mergescan: usize,
    pub patch: usize,
}

/// Take `len` bytes of the file. The next ones start behind them.
fn take(position: &mut usize, len: usize) -> Option<usize> {
    let start = *position;
    *position = start.checked_add(len)?;
    Some(start)
}

fn align(position: &mut usize) -> Result<(), Failure> {
    *position = position.checked_next_multiple_of(8).ok_or(Failure::DoesNotFit)?;
    Ok(())
}

/// Give the tables of every record a place behind all paths, which start at `paths`. Also returns where they end.
#[inline]
pub fn place<'r, 'link, T>(
    records: &'r [Record<'link>],
    paths: usize,
    mut encoded: impl FnMut(&'r Record<'link>) -> Option<Encoded<T>>,
) -> Option<(Vec<Row<T>>, usize)> {
    let mut position = behind_paths(records, paths)?;
    let mut rows = Vec::with_capacity(records.len());
    for r in records {
        rows.push(place_row(r, encoded(r)?, &mut position)?);
    }
    Some((rows, position))
}

#[inline]
fn behind_paths(records: &[Record<'_>], mut position: usize) -> Option<usize> {
    for r in records {
        position = position.checked_add(r.path.len())?;
    }
    position.checked_next_multiple_of(8)
}

#[inline]
fn place_row<T>(r: &Record<'_>, len: Encoded<T>, position: &mut usize) -> Option<Row<T>> {
    let meta = take(position, size_of_val(r.meta))?;
    let sig = take(position, size_of_val(r.sig))?;
    let seclens = take(position, size_of_val(r.seclens))?;
    align(position).ok()?;
    let gc = take(position, len.gc)?;
    align(position).ok()?;
    let mergescan = take(position, len.mergescan)?;
    align(position).ok()?;
    let patch = take(position, len.patch)?;
    align(position).ok()?;
    Some(Row {
        plan: len.plan,
        meta,
        sig,
        seclens,
        gc,
        gc_len: len.gc,
        mergescan,
        mergescan_len: len.mergescan,
        patch,
        patch_len: len.patch,
    })
}

#[inline]
pub fn range_mut(data: &mut [u8], offset: usize, len: usize) -> Option<&mut [u8]> {
    data.get_mut(offset..offset.checked_add(len)?)
}

fn entry<T>(r: &Record<'_>, row: &Row<T>, path: usize) -> CacheEntryRecord {
    CacheEntryRecord {
        path_offset: path,
        path_len: r.path.len(),
        size: r.size,
        mtime_ns: r.mtime_ns,
        stamp: r.stamp,
        symbol_count: r.nsyms,
        first_global: r.first_global,
        string_table_len: r.strtab_len,
        metadata_offset: row.meta,
        symbol_table_hash: r.symtab_hash,
        metadata_count: r.meta.len(),
        signature_offset: row.sig,
        signature_count: r.sig.len(),
        section_lengths_offset: row.seclens,
        section_lengths_count: r.seclens.len(),
        gc_precompute_offset: row.gc,
        gc_precompute_len: row.gc_len,
        merge_scan_offset: row.mergescan,
        merge_scan_len: row.mergescan_len,
        patch_offset: row.patch,
        patch_len: row.patch_len,
    }
}

/// Write the entry and the path of every record.
#[inline]
pub fn write_entries<T>(data: &mut [u8], records: &[Record<'_>], rows: &[Row<T>], paths: usize) -> Result<(), Failure> {
    let mut path = paths;
    for (i, (r, row)) in records.iter().zip(rows).enumerate() {
        entry(r, row, path).encode_at(data, i).ok_or(Failure::DoesNotFit)?;
        range_mut(data, path, r.path.len()).ok_or(Failure::DoesNotFit)?.copy_from_slice(r.path.as_bytes());
        path += r.path.len();
    }
    Ok(())
}

/// Fill the tables of one input. `data` starts at `base` in the file.
pub fn fill<T>(
    data: &mut [u8],
    base: usize,
    r: &Record<'_>,
    row: &Row<T>,
    gc: impl FnOnce(&mut [u8]) -> Result<(), Failure>,
    mergescan: impl FnOnce(&mut [u8]) -> Result<(), Failure>,
    patch: impl FnOnce(&mut [u8]) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let bytes = bytemuck::cast_slice(r.meta);
    table_mut(data, base, row.meta, bytes.len()).ok_or(Failure::DoesNotFit)?.copy_from_slice(bytes);
    let bytes = bytemuck::cast_slice(r.sig);
    table_mut(data, base, row.sig, bytes.len()).ok_or(Failure::DoesNotFit)?.copy_from_slice(bytes);
    let bytes = bytemuck::cast_slice(r.seclens);
    table_mut(data, base, row.seclens, bytes.len()).ok_or(Failure::DoesNotFit)?.copy_from_slice(bytes);
    gc(table_mut(data, base, row.gc, row.gc_len).ok_or(Failure::DoesNotFit)?)?;
    mergescan(table_mut(data, base, row.mergescan, row.mergescan_len).ok_or(Failure::DoesNotFit)?)?;
    patch(table_mut(data, base, row.patch, row.patch_len).ok_or(Failure::DoesNotFit)?)
}

fn table_mut(data: &mut [u8], base: usize, offset: usize, len: usize) -> Option<&mut [u8]> {
    range_mut(data, offset.checked_sub(base)?, len)
}

/// The checksum of the patch in entry `index`, or zero without one.
#[inline]
pub fn patch_check(data: &[u8], index: usize) -> u32 {
    CacheHeader::data_offset(index)
        .and_then(CacheEntryRecord::mtime_field_offset)
        .and_then(|at| bald_binary_read::read_u32_le(data, CacheEntryRecord::patch_check_field_offset(at)))
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::{Encoded, place, range_mut};
    use bald_input_cache_records::Record;

    fn record(path: &str) -> Record<'_> {
        Record {
            path,
            size: 0,
            mtime_ns: 0,
            stamp: 0,
            nsyms: 0,
            first_global: 0,
            strtab_len: 0,
            symtab_hash: 0,
            meta: &[],
            sig: &[],
            seclens: &[],
            gcpre: None,
            mergescan: Vec::new(),
            data: &[],
            jobs: Vec::new(),
            opaque: Box::default(),
            deletions: Vec::new(),
            sym_slots: Vec::new(),
            fde_slots: Vec::new(),
            dynsym_slots: Vec::new(),
        }
    }

    #[test]
    fn tables_follow_the_paths_and_one_another_and_an_overflow_is_refused() {
        let records = [record("a.o"), record("bc")];
        let encoded = |_: &_| Some(Encoded { plan: (), gc: 3, mergescan: 0, patch: 9 });
        let (rows, end) = place(&records, 100, encoded).unwrap();
        let at: Vec<_> = rows.iter().map(|r| (r.meta, r.sig, r.seclens, r.gc, r.mergescan, r.patch)).collect();
        assert_eq!(at, [(112, 112, 112, 112, 120, 120), (136, 136, 136, 136, 144, 144)]);
        assert_eq!(end, 160);
        assert!(place(&records, usize::MAX - 4, encoded).is_none());
        assert!(place(&records, usize::MAX - 40, encoded).is_none());
    }

    #[test]
    fn a_range_ends_inside_the_file() {
        let mut bytes = [0u8; 4];
        assert!(range_mut(&mut bytes, 3, 2).is_none());
        assert!(range_mut(&mut bytes, 1, usize::MAX).is_none());
        assert_eq!(range_mut(&mut bytes, 1, 3).map(|range| range.len()), Some(3));
    }
}
