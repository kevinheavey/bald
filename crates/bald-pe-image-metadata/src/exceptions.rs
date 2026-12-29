//! The exception directory, once the rows of all inputs are in place.
use bald_binary_read::endian::{ByteOrder, Le};
use std::num::TryFromIntError;

/// The `.pdata` section of the image.
#[derive(Clone, Copy)]
pub struct Table {
    pub rva: u64,
    pub file_off: u64,
    pub size: u64,
    /// The offset and size of an incremental link's reserve after the
    /// records, which is not part of the table. Empty elsewhere.
    pub reserve: (u64, u64),
    pub arm64: bool,
    pub i386: bool,
}

/// Why a table can't be written.
#[derive(Debug)]
pub enum Fault {
    /// Its size is not whole records.
    Partial { size: u64, record_size: u64 },
    /// A number exceeds `usize`: which one.
    Wide(TryFromIntError, &'static str),
    /// It ends past the image.
    Outside { count: usize, record_size: usize, base: usize, len: usize },
}

/// Sort the records by address, for the unwinder's binary search, and return
/// the directory's address and size.
pub fn write(
    par: &bald_par::Par,
    file: &mut [u8],
    table: Table,
    mingw: bool,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<[u64; 2], Fault> {
    let record_size = if table.arm64 { 8usize } else { 12usize };
    let reserved = table.reserve.1 != 0;
    let size = if reserved { table.reserve.0 } else { table.size };
    let section_size = usize::try_from(size).map_err(|e| Fault::Wide(e, "PE .pdata size exceeds usize"))?;
    if table.i386 {
        // x86 has no x64 RUNTIME_FUNCTION format. Preserve the input table
        // and advertise its range as LLD does, without sorting x64 records.
        return Ok(if table.rva == 0 || size == 0 { [0, 0] } else { [table.rva, size] });
    }
    if !section_size.is_multiple_of(record_size) {
        return Err(Fault::Partial { size, record_size: record_size as u64 });
    }
    if table.rva == 0 || section_size < record_size {
        return Ok([0, 0]);
    }
    let base =
        usize::try_from(table.file_off).map_err(|e| Fault::Wide(e, "PE .pdata file offset exceeds usize"))?;
    let len = file.len();
    let Some(records) = base.checked_add(section_size).and_then(|end| file.get_mut(base..end)) else {
        return Err(Fault::Outside { count: section_size / record_size, record_size, base, len });
    };
    match reuse {
        Some(session) => reuse_or_sort(par, records, table.arm64, session),
        None => sort(par, records, table.arm64),
    }
    if mingw && reserved {
        repeat_last(file, base, section_size, table.reserve.1, record_size)?;
    }
    Ok([table.rva, size])
}

/// Take the order of the last link if it sorted the same records.
fn reuse_or_sort(par: &bald_par::Par, records: &mut [u8], arm64: bool, session: &bald_relink_reuse::Session) {
    let mut key = bald_relink_reuse::Key::default();
    key.bytes(b"pe-exception-order");
    key.word(if arm64 { 8 } else { 12 });
    key.bytes(records);
    let key = key.finish();
    if !session.reuse::<false>(key, records) {
        sort(par, records, arm64);
        session.record(key, records);
    }
}

/// GNU strip and objcopy take the whole section for the table: repeat the
/// last record over the reserve, so that it stays sorted.
fn repeat_last(file: &mut [u8], base: usize, start: usize, len: u64, record_size: usize) -> Result<(), Fault> {
    let len = usize::try_from(len).map_err(|e| Fault::Wide(e, "PE .pdata size exceeds usize"))?;
    let (table, reserve) = file.split_at_mut(base + start);
    let last = &table[base + start - record_size..];
    let len = len.min(reserve.len());
    for record in reserve[..len].chunks_exact_mut(record_size) {
        record.copy_from_slice(last);
    }
    Ok(())
}

fn sort(par: &bald_par::Par, records: &mut [u8], arm64: bool) {
    if arm64 {
        sort_records::<8>(par, records);
    } else {
        sort_records::<12>(par, records);
    }
}

fn sort_records<const N: usize>(par: &bald_par::Par, bytes: &mut [u8]) {
    let (records, remainder) = bytes.as_chunks_mut::<N>();
    debug_assert!(remainder.is_empty());
    par.sort_by_key(records, |record| Le::get_at::<u32>(record, 0));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_exception_sort_preserves_equal_rva_order_and_payloads() {
        fn check<const N: usize>() {
            let mut records: Vec<[u8; N]> = (0..32768u32)
                .map(|i| {
                    let mut record = [0xa5; N];
                    Le::put_at::<u32>(&mut record, 0, i.wrapping_mul(7919) % 8192);
                    Le::put_at::<u32>(&mut record, 4, i);
                    record
                })
                .collect();
            let mut expected = records.clone();
            expected.sort_by_key(|record| Le::get_at::<u32>(record, 0));
            let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
            bald_test_support_par::install(&pool, |par| sort_records::<N>(par, records.as_flattened_mut()));
            assert_eq!(records, expected);
        }
        check::<8>();
        check::<12>();
    }
}
