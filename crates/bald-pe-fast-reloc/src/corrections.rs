//! The list for MinGW's startup code, which corrects the uses of a DLL's data
//! that an object does not know to be imported.

use bald_binary_read::endian::{ByteOrder, Le};

/// The bytes of a row: three words, as in the header.
pub const ROW: usize = 12;

/// Write the list into `bytes`: the version of its format, and a row for each
/// use with the import slot, the field and the field's width in bits. The
/// caller has made room for as many rows as there are.
pub fn write_corrections<E, R: Iterator<Item = Result<[u32; 3], E>>>(bytes: &mut [u8], rows: R) -> Result<(), E> {
    let mut at = 0;
    put_row(bytes, at, [0, 0, 1]);
    for row in rows {
        at += ROW;
        put_row(bytes, at, row?);
    }
    Ok(())
}

fn put_row(bytes: &mut [u8], at: usize, [first, second, third]: [u32; 3]) {
    Le::put_at::<u32>(bytes, at, first);
    Le::put_at::<u32>(bytes, at + 4, second);
    Le::put_at::<u32>(bytes, at + 8, third);
}

#[test]
fn rows_follow_the_version() {
    let mut bytes = [0xff; 36];
    let rows = [Ok([1, 2, 32]), Ok([3, 0x1234_5678, 64])];
    write_corrections::<(), _>(&mut bytes, rows.into_iter()).unwrap();
    let words: Vec<u32> = bytes.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
    assert_eq!(words, [0, 0, 1, 1, 2, 32, 3, 0x1234_5678, 64]);
    assert_eq!(write_corrections(&mut bytes, [Err("no slot")].into_iter()), Err("no slot"));
}
