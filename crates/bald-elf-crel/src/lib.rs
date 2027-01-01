use anyhow::Result;
use bald_elf_abi::Rela;
use bald_error::implementation::integer_context as int_context;
use bald_reloc_records::CompactRela;
use std::mem::MaybeUninit;

/// Why a CREL table failed to decode. The hot loop carries this one-byte
/// error instead of an `anyhow` value, so its cursor stays in a register.
#[derive(Clone, Copy, Debug)]
enum Malformed {
    TruncatedLeb,
    LebOverflow,
    UnterminatedLeb,
    TruncatedRecords,
    TruncatedRecord,
    CountChanged,
    TrailingBytes,
    WideRecord,
}

impl std::fmt::Display for Malformed {
    #[cold]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::TruncatedLeb => "truncated CREL LEB128 value",
            Self::LebOverflow => "CREL LEB128 value overflows 64 bits",
            Self::UnterminatedLeb => "unterminated CREL LEB128 value",
            Self::TruncatedRecords => "truncated CREL records",
            Self::TruncatedRecord => "truncated CREL record",
            Self::CountChanged => "CREL record count changed",
            Self::TrailingBytes => "trailing bytes in CREL table",
            Self::WideRecord => "CREL record requires full-width storage",
        })
    }
}

impl std::error::Error for Malformed {}

/// A validated header and its original record stream.
#[derive(Clone, Copy)]
pub struct CrelTable<'a> {
    bytes: &'a [u8],
    header: u64,
    pos: usize,
}

pub struct ExplicitAddends<'a>(CrelTable<'a>);
impl ExplicitAddends<'_> {
    pub fn decode(self) -> Result<Vec<Rela>> {
        self.0.decode()
    }
}

pub struct InitializedRows<'a, T> {
    pub rows: &'a [T],
    pub maximum: u32,
    pub largest_offset: u64,
}
pub enum CompactDecode<T> {
    Complete(T),
    NeedsFull,
}

impl<'a> CrelTable<'a> {
    #[inline(always)]
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        let table = Self::header(bytes)?;
        // Every record needs a byte. Bound the count before allocating.
        if table.count() > bytes.len() - table.pos {
            return Err(Malformed::TruncatedRecords.into());
        }
        Ok(table)
    }

    // Callers with preallocated storage already check the declared count
    // against its length. The loop checks each record as it consumes it.
    #[inline(always)]
    fn header(bytes: &'a [u8]) -> Result<Self> {
        let mut pos = 0;
        let header = leb::<false>(bytes, &mut pos)?;
        usize::try_from(header >> 3).map_err(|e| int_context(e, "CREL count exceeds address space"))?;
        Ok(Self { bytes, header, pos })
    }
    pub fn count(self) -> usize {
        (self.header >> 3) as usize
    }
    pub fn explicit(self) -> Option<ExplicitAddends<'a>> {
        (self.header & 4 != 0).then_some(ExplicitAddends(self))
    }

    #[inline(always)]
    pub fn full<'o>(self, out: &'o mut [MaybeUninit<Rela>]) -> Result<InitializedRows<'o, Rela>> {
        if self.count() != out.len() {
            return Err(Malformed::CountChanged.into());
        }
        Ok(decode_records(self.bytes, self.pos, self.header, out, Ok)?)
    }
    #[inline(always)]
    pub fn compact<'o>(
        self,
        out: &'o mut [MaybeUninit<CompactRela>],
    ) -> Result<CompactDecode<InitializedRows<'o, CompactRela>>> {
        Ok(self.fill_compact(out)?.map_or(CompactDecode::NeedsFull, CompactDecode::Complete))
    }

    #[inline(always)]
    fn fill_compact<'o>(
        self,
        out: &'o mut [MaybeUninit<CompactRela>],
    ) -> Result<Option<InitializedRows<'o, CompactRela>>> {
        if self.count() != out.len() {
            return Err(Malformed::CountChanged.into());
        }
        Self::compact_rows(self.bytes, self.pos, self.header, out)
    }

    // Keep the large record loop out of the caller while passing the cursor
    // and header by value. Inlining it here slowed small-delta CREL tables.
    #[inline(never)]
    fn compact_rows<'o>(
        bytes: &[u8],
        pos: usize,
        header: u64,
        out: &'o mut [MaybeUninit<CompactRela>],
    ) -> Result<Option<InitializedRows<'o, CompactRela>>> {
        match decode_records(bytes, pos, header, out, |record| CompactRela::encode(record).ok_or(Malformed::WideRecord))
        {
            Ok(rows) => Ok(Some(rows)),
            Err(Malformed::WideRecord) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    pub fn compact_vec(self, buffer: &mut Vec<CompactRela>) -> Result<CompactDecode<()>> {
        buffer.clear();
        buffer.reserve(self.count());
        match self.compact(&mut buffer.spare_capacity_mut()[..self.count()])? {
            CompactDecode::Complete(_) => {
                // SAFETY: the complete prefix of exactly count rows was initialized.
                unsafe { buffer.set_len(self.count()) };
                Ok(CompactDecode::Complete(()))
            }
            CompactDecode::NeedsFull => Ok(CompactDecode::NeedsFull),
        }
    }
    pub fn full_vec(self, buffer: &mut Vec<Rela>) -> Result<()> {
        buffer.clear();
        buffer.reserve(self.count());
        self.full(&mut buffer.spare_capacity_mut()[..self.count()])?;
        // SAFETY: full initialized the entire requested prefix.
        unsafe { buffer.set_len(self.count()) };
        Ok(())
    }
    pub fn decode(self) -> Result<Vec<Rela>> {
        let mut rows = uninit_rows(self.count());
        self.full(&mut rows)?;
        // SAFETY: full initialized every slot.
        Ok(unsafe { initialized_rows(rows) })
    }
}

fn uninit_rows(count: usize) -> Vec<MaybeUninit<Rela>> {
    let mut rows = Vec::with_capacity(count);
    // SAFETY: the vector has this capacity, and MaybeUninit needs no value.
    unsafe { rows.set_len(count) };
    rows
}

/// # Safety
/// Every slot holds a row.
unsafe fn initialized_rows(rows: Vec<MaybeUninit<Rela>>) -> Vec<Rela> {
    let mut rows = std::mem::ManuallyDrop::new(rows);
    // SAFETY: MaybeUninit has the layout of its content, which is there. The old vector never frees its memory.
    unsafe { Vec::from_raw_parts(rows.as_mut_ptr().cast(), rows.len(), rows.capacity()) }
}

pub fn count(bytes: &[u8]) -> Result<usize> {
    Ok(CrelTable::parse(bytes)?.count())
}
pub fn decode_into(bytes: &[u8], out: &mut [MaybeUninit<Rela>]) -> Result<u32> {
    Ok(CrelTable::header(bytes)?.full(out)?.maximum)
}
/// A non-fitting row requires decoding the entire original table.
pub fn try_decode_compact_into(bytes: &[u8], out: &mut [MaybeUninit<CompactRela>]) -> Result<Option<u32>> {
    Ok(CrelTable::header(bytes)?.fill_compact(out)?.map(|rows| rows.maximum))
}

/// The record loop. A by-value index rather than a `&mut &[u8]` cursor: the
/// slice form made every LEB128 read store the cursor back to the stack.
#[inline(always)]
fn decode_records<'o, T>(
    bytes: &[u8],
    mut pos: usize,
    header: u64,
    out: &'o mut [MaybeUninit<T>],
    mut convert: impl FnMut(Rela) -> Result<T, Malformed>,
) -> Result<InitializedRows<'o, T>, Malformed> {
    let addends = header & 4 != 0;
    let flags = if addends { 3 } else { 2 };
    let scale = (header & 3) as u32;
    let (mut offset, mut symbol, mut kind, mut addend) = (0u64, 0u32, 0u32, 0u64);
    let mut max_symbol = 0u32;
    let mut largest_offset = 0u64;
    for slot in &mut *out {
        let Some(&first) = bytes.get(pos) else {
            return Err(Malformed::TruncatedRecord);
        };
        pos += 1;
        offset = offset.wrapping_add(advance(bytes, &mut pos, first, flags)?);
        symbol = next_symbol(bytes, &mut pos, first, symbol, &mut max_symbol)?;
        kind = changed(bytes, &mut pos, first & 2 != 0, u64::from(kind))? as u32;
        addend = changed(bytes, &mut pos, addends && first & 4 != 0, addend)?;
        largest_offset = largest_offset.max(offset.wrapping_shl(scale));
        slot.write(convert(Rela {
            r_offset: offset.wrapping_shl(scale),
            r_info: (u64::from(symbol) << 32) | u64::from(kind),
            r_addend: addend as i64,
        })?);
    }
    if pos != bytes.len() {
        return Err(Malformed::TrailingBytes);
    }
    // SAFETY: the loop above wrote every slot or returned.
    let rows = unsafe { out.assume_init_ref() };
    Ok(InitializedRows { rows, maximum: max_symbol, largest_offset })
}

/// How far the offset moves. Its low bits share the record's first byte with the flags.
#[inline(always)]
fn advance(bytes: &[u8], pos: &mut usize, first: u8, flags: u32) -> Result<u64, Malformed> {
    let low = u64::from(first & 0x7f) >> flags;
    if first & 0x80 == 0 {
        return Ok(low);
    }
    Ok(low | leb::<false>(bytes, pos)?.wrapping_shl(7 - flags))
}

/// The row's symbol. `highest` is the largest one so far.
#[inline(always)]
fn next_symbol(bytes: &[u8], pos: &mut usize, first: u8, symbol: u32, highest: &mut u32) -> Result<u32, Malformed> {
    if first & 1 == 0 {
        return Ok(symbol);
    }
    let symbol = symbol.wrapping_add(leb::<true>(bytes, pos)? as u32);
    *highest = (*highest).max(symbol);
    Ok(symbol)
}

/// A field's next value: the record holds a signed delta if the field changes.
#[inline(always)]
fn changed(bytes: &[u8], pos: &mut usize, changes: bool, value: u64) -> Result<u64, Malformed> {
    if !changes {
        return Ok(value);
    }
    Ok(value.wrapping_add(leb::<true>(bytes, pos)?))
}

/// Whether the table's records carry explicit addends (RELA rather than
/// REL semantics).
pub fn has_addends(bytes: &[u8]) -> Result<bool> {
    Ok(leb::<false>(bytes, &mut 0)? & 4 != 0)
}

pub fn decode(bytes: &[u8]) -> Result<Vec<Rela>> {
    CrelTable::parse(bytes)?.decode()
}

// A terminal byte has seven value bits. Flipping bit six and subtracting
// the bias sign-extends those bits without branching on the sign.
#[inline(always)]
fn terminal<const SIGNED: bool>(byte: u8) -> u64 {
    if SIGNED { u64::from(byte ^ 64).wrapping_sub(64) } else { u64::from(byte) }
}

/// Read one LEB128 value at `pos`, advancing it. Most deltas fit one byte.
#[inline(always)]
fn leb<const SIGNED: bool>(bytes: &[u8], pos: &mut usize) -> Result<u64, Malformed> {
    // Most offset, symbol, type and addend deltas take one or two
    // bytes. Leave the cursor untouched on a miss so the loop still
    // diagnoses truncated and overflowing values at the same position.
    if let Some(&first) = bytes.get(*pos) {
        if first < 128 {
            *pos += 1;
            return Ok(terminal::<SIGNED>(first));
        }
        if let Some(&second) = bytes.get(*pos + 1)
            && second < 128
        {
            *pos += 2;
            return Ok(u64::from(first & 0x7f) | (terminal::<SIGNED>(second) << 7));
        }
    }
    let mut value = 0u64;
    let mut shift = 0u32;
    loop {
        let Some(&byte) = bytes.get(*pos) else {
            return Err(Malformed::TruncatedLeb);
        };
        *pos += 1;
        let payload = byte & 0x7f;
        if shift == 63 && if SIGNED { payload != 0 && payload != 0x7f } else { payload > 1 } {
            return Err(Malformed::LebOverflow);
        }
        value |= u64::from(payload) << shift;
        if byte & 0x80 == 0 {
            if SIGNED && byte & 0x40 != 0 && shift < 63 {
                value |= u64::MAX << (shift + 7);
            }
            return Ok(value);
        }
        shift += 7;
        if shift > 63 {
            return Err(Malformed::UnterminatedLeb);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fields(row: Rela) -> (u64, u32, u32, i64) {
        (row.r_offset, row.sym(), row.rtype(), row.r_addend)
    }

    #[test]
    #[ignore = "component performance measurement"]
    fn benchmark_decode_records() {
        use std::{hint::black_box, time::Instant};
        for (count, iterations) in [(0usize, 20000), (1, 10000), (32, 1000), (65536, 10)] {
            for (shape, addends) in [
                ("stable", true),
                ("small", true),
                ("unsigned", true),
                ("long", true),
                ("wide", true),
                ("small", false),
            ] {
                let mut state = 0x0078_324a_bc91_u64;
                let rows: Vec<_> = (0..count)
                    .map(|i| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        let offset = i as u64
                            * match shape {
                                "unsigned" => 4096,
                                "wide" => 1 << 40,
                                _ => 8,
                            };
                        let (sym, kind, addend) = match shape {
                            "stable" | "unsigned" => (1, 8, -4),
                            "long" => (state as u32, (state >> 32) as u32, i64::from(state as i32)),
                            "wide" => (state as u32, (state >> 32) as u32, state as i64),
                            _ => (i as u32, (i % 7) as u32, if i.is_multiple_of(2) { -4 } else { 4 }),
                        };
                        (offset, sym, kind, if addends { addend } else { 0 })
                    })
                    .collect();
                let bytes = encode(&rows, addends, 0);
                let expected_max = rows.iter().map(|r| r.1).max().unwrap_or(0);
                for compact in [false, true] {
                    if compact && (matches!(shape, "long" | "wide") || shape == "unsigned" && count > 1024) {
                        continue;
                    }
                    let mut full = vec![MaybeUninit::uninit(); if compact { 0 } else { count }];
                    let mut small = vec![MaybeUninit::uninit(); if compact { count } else { 0 }];
                    let table = CrelTable::parse(&bytes).unwrap();
                    let actual: Vec<_> = if compact {
                        let CompactDecode::Complete(decoded) = table.compact(&mut small).unwrap() else {
                            panic!("expected compact records");
                        };
                        assert_eq!(decoded.maximum, expected_max);
                        decoded.rows.iter().map(|r| fields(r.decode())).collect()
                    } else {
                        let decoded = table.full(&mut full).unwrap();
                        assert_eq!(decoded.maximum, expected_max);
                        decoded.rows.iter().copied().map(fields).collect()
                    };
                    assert_eq!(actual, rows);
                    let fingerprint = rows.iter().fold(0u64, |h, &(o, s, t, a)| {
                        [o, u64::from(s), u64::from(t), a as u64]
                            .into_iter()
                            .fold(h, |h, v| h.wrapping_mul(31).wrapping_add(v))
                    });
                    let start = Instant::now();
                    for _ in 0..iterations {
                        black_box(if compact {
                            try_decode_compact_into(black_box(&bytes), black_box(&mut small)).unwrap().unwrap()
                        } else {
                            decode_into(black_box(&bytes), black_box(&mut full)).unwrap()
                        });
                    }
                    let ns = start.elapsed().as_nanos();
                    println!(
                        "BENCH {{\"case\":\"{count}-{shape}-{compact}-{addends}\",\"iterations\":{iterations},\"ns\":{ns},\"records\":{count},\"bytes\":{},\"fingerprint\":{fingerprint}}}",
                        bytes.len()
                    );
                }
            }
        }
    }

    #[test]
    fn fallback_exposes_no_prefix() {
        let mut buffer = Vec::new();
        let wide = encode(&[(0, 1, 1, 0), (1, 1, 4096, 0)], true, 0);
        let table = CrelTable::parse(&wide).unwrap();
        assert!(matches!(table.compact_vec(&mut buffer).unwrap(), CompactDecode::NeedsFull));
        assert!(buffer.is_empty());
        assert_eq!(table.explicit().unwrap().decode().unwrap().len(), 2);
        assert!(CrelTable::parse(&[0]).unwrap().explicit().is_none());
    }
    #[test]
    fn delta_flags_scale_and_negative_addends() {
        // Three addend-bearing records, offsets scaled by four.
        let relas = decode(&[30, 7, 2, 4, 0x7c, 9, 0x7f, 0x8e, 1, 0x7d, 8]).unwrap();
        assert_eq!(
            relas.iter().map(|r| (r.r_offset, r.sym(), r.rtype(), r.r_addend)).collect::<Vec<_>>(),
            [(0, 2, 4, -4), (4, 1, 4, -4), (72, 1, 1, 4)]
        );
    }

    #[test]
    fn short_leb_handles_every_sign_and_terminator_position() {
        for last in 0u8..128 {
            let one = [0xff, last, 0x80];
            let mut here = 1;
            assert_eq!(leb::<false>(&one, &mut here).unwrap(), u64::from(last));
            assert_eq!(here, 2);
            let mut here = 1;
            let signed = if last < 64 { i64::from(last) } else { i64::from(last) - 128 };
            assert_eq!(leb::<true>(&one, &mut here).unwrap() as i64, signed);
            assert_eq!(here, 2);
            // Nonminimal encodings are valid too.
            for low in 0u8..128 {
                let two = [0xff, 0x80 | low, last, 0x80];
                let mut here = 1;
                assert_eq!(leb::<false>(&two, &mut here).unwrap(), u64::from(last) * 128 + u64::from(low));
                assert_eq!(here, 3);
                let mut here = 1;
                assert_eq!(leb::<true>(&two, &mut here).unwrap() as i64, signed * 128 + i64::from(low));
                assert_eq!(here, 3);
            }
        }
    }

    #[test]
    fn longer_leb_restarts_at_the_same_byte() {
        for len in 0..10 {
            let mut here = 1;
            assert!(matches!(leb::<true>(&[0x80; 11][..=len], &mut here), Err(Malformed::TruncatedLeb)));
            assert_eq!(here, len + 1);
        }
        let mut bytes = [0x80; 11];
        for (last, expected) in [(0, 0), (0x7f, 1 << 63)] {
            bytes[10] = last;
            let mut here = 1;
            assert_eq!(leb::<true>(&bytes, &mut here).unwrap(), expected);
            assert_eq!(here, 11);
        }
        for last in [1, 0x7e, 0x81] {
            bytes[10] = last;
            let mut here = 1;
            assert!(matches!(leb::<true>(&bytes, &mut here), Err(Malformed::LebOverflow)));
            assert_eq!(here, 11);
        }
        bytes[10] = 0xff;
        let mut here = 1;
        assert!(matches!(leb::<true>(&bytes, &mut here), Err(Malformed::UnterminatedLeb)));
        assert_eq!(here, 11);
        bytes[10] = 2;
        let mut here = 1;
        assert!(matches!(leb::<false>(&bytes, &mut here), Err(Malformed::LebOverflow)));
        assert_eq!(here, 11);
    }

    #[test]
    fn malformed_counts_and_leb_values_are_errors() {
        for bytes in [&[][..], &[0x80], &[20, 7], &[12, 7, 0x80], &[0, 1], &[0xff; 11]] {
            assert!(decode(bytes).is_err(), "{bytes:?}");
        }
    }
    #[test]
    fn no_addends_and_wrapping_symbol_deltas() {
        let r = decode(&[16, 3, 0x7f, 1, 5, 1]).unwrap();
        assert_eq!((r[0].sym(), r[1].sym(), r[1].r_offset, r[1].r_addend), (u32::MAX, 0, 1, 0));
    }

    fn uleb(out: &mut Vec<u8>, mut value: u64) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                out.push(byte);
                return;
            }
            out.push(byte | 0x80);
        }
    }

    fn sleb(out: &mut Vec<u8>, mut value: i64) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0) {
                out.push(byte);
                return;
            }
            out.push(byte | 0x80);
        }
    }

    /// LLVM's `encodeCrel`, for round trips through every LEB128 width.
    fn encode(relas: &[(u64, u32, u32, i64)], addends: bool, shift: u64) -> Vec<u8> {
        let mut out = Vec::new();
        uleb(&mut out, (relas.len() as u64) << 3 | u64::from(addends) << 2 | shift);
        let flags = if addends { 3 } else { 2 };
        let (mut offset, mut symbol, mut kind, mut addend) = (0u64, 0u32, 0u32, 0i64);
        for &(r_offset, sym, rtype, r_addend) in relas {
            let delta = (r_offset >> shift).wrapping_sub(offset);
            offset = r_offset >> shift;
            let sym_delta = sym.wrapping_sub(symbol) as i32;
            let type_delta = rtype.wrapping_sub(kind) as i32;
            let addend_delta = r_addend.wrapping_sub(addend);
            let mut first = delta << flags | u64::from(sym_delta != 0) | u64::from(type_delta != 0) << 1;
            if addends {
                first |= u64::from(addend_delta != 0) << 2;
            }
            if first < 0x80 {
                out.push(first as u8);
            } else {
                out.push(first as u8 | 0x80);
                uleb(&mut out, delta >> (7 - flags));
            }
            if sym_delta != 0 {
                sleb(&mut out, i64::from(sym_delta));
                symbol = sym;
            }
            if type_delta != 0 {
                sleb(&mut out, i64::from(type_delta));
                kind = rtype;
            }
            if addends && addend_delta != 0 {
                sleb(&mut out, addend_delta);
                addend = r_addend;
            }
        }
        out
    }

    #[test]
    fn round_trips_every_leb_width() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for (addends, shift) in [(true, 0), (false, 0), (true, 3), (false, 2)] {
            let mut offset = 0u64;
            let relas: Vec<_> = (0..4096)
                .map(|_| {
                    // Mostly small steps, sometimes huge ones and full-width values.
                    let width = next() % 64;
                    offset = offset.wrapping_add(next() >> (63 - width.min(62)));
                    let addend = match next() % 4 {
                        0 => -4,
                        1 => next() as i64,
                        _ => (next() % 512) as i64 - 256,
                    };
                    let sym = if next() % 8 == 0 { next() as u32 } else { (next() % 300) as u32 };
                    (offset >> shift << shift, sym, (next() % 42) as u32, if addends { addend } else { 0 })
                })
                .collect();
            let decoded = decode(&encode(&relas, addends, shift)).unwrap();
            let got: Vec<_> = decoded.iter().map(|r| (r.r_offset, r.sym(), r.rtype(), r.r_addend)).collect();
            assert_eq!(got, relas, "addends={addends} shift={shift}");
        }
    }

    #[test]
    fn greatest_offset_counts_scaled_rows_before_a_decrease() {
        for high in [0x1000, u64::MAX - 7] {
            let rows = [(0, 3, 5, 0), (high, 1, 0, 0), (8, 2, 0, 0)];
            let bytes = encode(&rows, true, 3);
            let table = CrelTable::parse(&bytes).unwrap();
            let mut full = [MaybeUninit::uninit(); 3];
            assert_eq!(table.full(&mut full).unwrap().largest_offset, high);
            if high <= u64::from(u32::MAX) {
                let mut compact = [MaybeUninit::uninit(); 3];
                let CompactDecode::Complete(decoded) = table.compact(&mut compact).unwrap() else {
                    panic!("expected compact records");
                };
                assert_eq!(decoded.largest_offset, high);
            }
        }
    }

    #[test]
    fn a_late_wide_row_preserves_the_full_table_and_error_checks() {
        for wide in [(1 << 22, 4, 2, 0), (12, 1 << 16, 2, -4), (12, 4, 1 << 10, 0), (12, 4, 2, -32769)] {
            let rows = [(0, 3, 5, 0), (8, 1, 0, 0), wide, (4, 10, 8, 7)];
            let mut bytes = encode(&rows, true, 0);
            let mut compact = Vec::new();
            let table = CrelTable::parse(&bytes).unwrap();
            assert!(matches!(table.compact_vec(&mut compact).unwrap(), CompactDecode::NeedsFull));
            assert!(compact.is_empty());
            let mut full = Vec::new();
            table.full_vec(&mut full).unwrap();
            assert_eq!(full.iter().copied().map(fields).collect::<Vec<_>>(), rows);
            bytes.pop();
            assert!(decode(&bytes).is_err());
        }
    }

    #[test]
    fn compact_decode_preserves_full_fields_and_requires_full_fallback() {
        for rows in
            [vec![], vec![(0, (1 << 16) - 1, (1 << 10) - 1, i16::MIN as i64), ((1 << 22) - 1, 0, 0, i16::MAX as i64)]]
        {
            let bytes = encode(&rows, true, 0);
            let mut compact = vec![MaybeUninit::uninit(); rows.len()];
            let expected_max = rows.iter().map(|row| row.1).max().unwrap_or(0);
            assert_eq!(try_decode_compact_into(&bytes, &mut compact).unwrap(), Some(expected_max));
            let mut full = vec![MaybeUninit::uninit(); rows.len()];
            assert_eq!(decode_into(&bytes, &mut full).unwrap(), expected_max);
            let table = CrelTable::parse(&bytes).unwrap();
            let CompactDecode::Complete(decoded) = table.compact(&mut compact).unwrap() else {
                panic!("expected compact records");
            };
            assert_eq!(decoded.maximum, expected_max);
            let got: Vec<_> = decoded.rows.iter().map(|row| fields(row.decode())).collect();
            assert_eq!(got, rows);
        }
        for row in [
            (1 << 22, 0, 0, 0),
            (0, 1 << 16, 0, 0),
            (0, 0, 1 << 10, 0),
            (0, 0, 0, i16::MAX as i64 + 1),
            (0, 0, 0, i16::MIN as i64 - 1),
            (1 << 32, 0, 0, 0),
            (u64::MAX, u32::MAX, u32::MAX, i64::MIN),
            (0, 0, 0, i32::MIN as i64 - 1),
            (0, 0, 0, i32::MAX as i64 + 1),
            (0, 0, 0, i64::MAX),
            (0, 1 << 20, 0, 0),
            (0, 0, 1 << 12, 0),
        ] {
            let bytes = encode(&[row], true, 0);
            assert_eq!(try_decode_compact_into(&bytes, &mut [MaybeUninit::uninit()]).unwrap(), None);
            let full = decode(&bytes).unwrap();
            assert_eq!((full[0].r_offset, full[0].sym(), full[0].rtype(), full[0].r_addend), row);
            let mut trailing = bytes.clone();
            trailing.push(0);
            // The caller MUST fully decode after None, including trailing checks.
            assert_eq!(try_decode_compact_into(&trailing, &mut [MaybeUninit::uninit()]).unwrap(), None);
            assert!(decode(&trailing).is_err());
        }
        assert!(try_decode_compact_into(&[8, 0], &mut []).is_err());
        assert!(try_decode_compact_into(&[12, 7, 0x80], &mut [MaybeUninit::uninit()]).is_err());
        assert!(try_decode_compact_into(&[0, 1], &mut []).is_err());
    }
}
