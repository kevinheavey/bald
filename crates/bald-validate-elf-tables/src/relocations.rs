//! Decode ordinary and compact explicit-addend tables into the same wire fields.
//! An invalid stream must never be mistaken for an empty relocation table.
use object::{LittleEndian as Le, elf, read::Bytes};

/// Count the obligations independently of the decoded rows. Callers
/// supply only validated explicit-addend relocation tables.
pub fn advertised(kind: u32, data: &[u8]) -> Option<usize> {
    match kind {
        elf::SHT_RELA => Some(data.len() / 24),
        elf::SHT_CREL => object::read::elf::CrelIterator::new(data).ok().map(|rows| rows.len()),
        _ => None,
    }
}

pub fn decode(
    kind: u32,
    data: &[u8],
    symbols: usize,
    mut emit: impl FnMut(u64, u32, usize, i64),
) -> Result<(), String> {
    if kind == elf::SHT_RELA {
        let entries = object::pod::slice_from_all_bytes::<elf::Rela64<Le>>(data).map_err(|_| "partial RELA record")?;
        for row in entries {
            let symbol = row.r_sym(Le, false) as usize;
            if symbol >= symbols {
                return Err(format!("invalid RELA symbol {symbol}"));
            }
            emit(row.r_offset.get(Le), row.r_type(Le, false), symbol, row.r_addend.get(Le));
        }
        return Ok(());
    }
    if kind != elf::SHT_CREL {
        return Err("expected a RELA or CREL table".into());
    }
    let mut bytes = Bytes(data);
    let header = bytes.read_uleb128().map_err(|_| "invalid CREL header")?;
    let count = header >> 3;
    let shift = header & 3;
    if header & 4 == 0 || count > bytes.len() as u64 {
        return Err("expected explicit CREL addends and a bounded count".into());
    }
    let (mut offset, mut symbol, mut ty, mut addend) = (0u64, 0u32, 0u32, 0i64);
    for _ in 0..count {
        // The offset delta and three flags together can occupy 67 bits.
        let flags = *bytes.read::<u8>().map_err(|_| "missing CREL offset")?;
        let mut delta = u64::from((flags & 0x7f) >> 3);
        if flags & 0x80 != 0 {
            let high = bytes.read_uleb128().map_err(|_| "invalid CREL offset")?;
            if high > u64::MAX >> 4 {
                return Err("CREL offset overflow".into());
            }
            delta |= high << 4;
        }
        // Deltas use modular arithmetic at the width of each wire field.
        offset = offset.wrapping_add(delta);
        if flags & 1 != 0 {
            symbol = symbol.wrapping_add(bytes.read_sleb128().map_err(|_| "invalid CREL symbol delta")? as u32);
        }
        if flags & 2 != 0 {
            ty = ty.wrapping_add(bytes.read_sleb128().map_err(|_| "invalid CREL type delta")? as u32);
        }
        if flags & 4 != 0 {
            addend = addend.wrapping_add(bytes.read_sleb128().map_err(|_| "invalid CREL addend delta")?);
        }
        if symbol as usize >= symbols {
            return Err(format!("invalid CREL symbol {symbol}"));
        }
        emit(offset << shift, ty, symbol as usize, addend);
    }
    if !bytes.is_empty() {
        return Err("trailing CREL bytes".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shifted_deltas_keep_unchanged_fields() {
        let stream = [30, 15, 3, 4, 124, 0x80, 1, 15, 126, 127, 4];
        assert_eq!(advertised(elf::SHT_CREL, &stream), Some(3));
        let mut rows = Vec::new();
        decode(elf::SHT_CREL, &stream, 4, |o, k, s, a| rows.push((o, k, s, a))).unwrap();
        assert_eq!(rows, [(4, 4, 3, -4), (68, 4, 3, -4), (72, 3, 1, 0)]);
        for end in 0..stream.len() {
            assert!(decode(elf::SHT_CREL, &stream[..end], 4, |_, _, _, _| {}).is_err());
        }
        assert!(decode(elf::SHT_CREL, &stream, 3, |_, _, _, _| {}).is_err());
    }

    #[test]
    fn invalid_counts_deltas_and_trailing_bytes() {
        for data in [
            &[4, 0][..],
            &[8, 0],
            &[20, 0],
            &[12, 2, 0x80],
            &[0xff; 11],
            &[12, 128, 128, 128, 128, 128, 128, 128, 128, 128, 16],
        ] {
            assert!(decode(elf::SHT_CREL, data, 10, |_, _, _, _| {}).is_err());
        }
    }
}
