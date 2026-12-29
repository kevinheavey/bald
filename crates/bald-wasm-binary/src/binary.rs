//! Checked WebAssembly binary primitives. All offsets refer to section payloads.
use anyhow::{Context, Result, bail, ensure};

pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
}
impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    pub fn done(&self) -> bool {
        self.pos == self.bytes.len()
    }
    pub fn finish(&self) -> Result<()> {
        ensure!(self.done(), "trailing bytes in section");
        Ok(())
    }
    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let result = bald_binary_read::slice(self.bytes, self.pos, n)
            .context("truncated WebAssembly input or offset overflow")?;
        self.pos += n;
        Ok(result)
    }
    pub fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    #[inline]
    pub fn u32(&mut self) -> Result<u32> {
        // Most section counts, flags, and small indices occupy one byte.
        // Keep that path inline without the general decoder's width setup.
        if let Some(&byte) = self.bytes.get(self.pos)
            && byte < 0x80
        {
            self.pos += 1;
            return Ok(u32::from(byte));
        }
        self.u32_multibyte()
    }
    #[inline(always)]
    fn u32_multibyte(&mut self) -> Result<u32> {
        if let Some((value, length)) = bald_binary_read::leb128::uleb128_2_or_3(self.bytes, self.pos) {
            self.pos += length;
            return Ok(value);
        }
        self.u32_general()
    }
    fn u32_general(&mut self) -> Result<u32> {
        // The common decoder accepts ten-byte u64 encodings; Wasm's u32
        // fields allow at most five, even when a longer encoding fits u32.
        let end = self.bytes.len().min(self.pos.saturating_add(5));
        let value = bald_binary_read::leb128::read_uleb128(&self.bytes[..end], &mut self.pos)
            .map_err(|e| anyhow::anyhow!("invalid u32 LEB128: {e:?}"))?;
        value.try_into().context("u32 LEB128 overflow")
    }
    #[inline]
    pub fn i32(&mut self) -> Result<i32> {
        // Zero offsets and small relocation addends use a single signed byte.
        if let Some(&byte) = self.bytes.get(self.pos)
            && byte < 0x80
        {
            self.pos += 1;
            return Ok((i32::from(byte) << 25) >> 25);
        }
        self.i32_multibyte()
    }
    fn i32_multibyte(&mut self) -> Result<i32> {
        // Relocation addends commonly need two or three signed bytes. Decode
        // those widths directly, including sign extension and padded values.
        if let Some(bytes) = self.bytes.get(self.pos..)
            && bytes.len() >= 2
        {
            let low = i32::from(bytes[0] & 0x7f);
            if bytes[1] < 0x80 {
                self.pos += 2;
                return Ok(((low | (i32::from(bytes[1]) << 7)) << 18) >> 18);
            }
            if bytes.len() >= 3 && bytes[2] < 0x80 {
                self.pos += 3;
                let value = low | (i32::from(bytes[1] & 0x7f) << 7) | (i32::from(bytes[2]) << 14);
                return Ok((value << 11) >> 11);
            }
        }
        self.i32_general()
    }
    fn i32_general(&mut self) -> Result<i32> {
        let end = self.bytes.len().min(self.pos.saturating_add(5));
        let value = bald_binary_read::leb128::read_sleb128(&self.bytes[..end], &mut self.pos)
            .map_err(|e| anyhow::anyhow!("invalid i32 LEB128: {e:?}"))?;
        value.try_into().context("i32 LEB128 overflow")
    }
    /// Signed 33-bit heap operands have a five-byte encoding limit.
    #[inline]
    pub fn i33(&mut self) -> Result<i64> {
        if let Some(&byte) = self.bytes.get(self.pos)
            && byte < 0x80
        {
            self.pos += 1;
            return Ok((i64::from(byte) << 57) >> 57);
        }
        self.i33_multibyte()
    }
    fn i33_multibyte(&mut self) -> Result<i64> {
        let end = self.bytes.len().min(self.pos.saturating_add(5));
        let value = bald_binary_read::leb128::read_sleb128(&self.bytes[..end], &mut self.pos)
            .map_err(|e| anyhow::anyhow!("invalid i33 LEB128: {e:?}"))?;
        ensure!((-(1i64 << 32)..=i64::from(u32::MAX)).contains(&value), "i33 LEB128 overflow");
        Ok(value)
    }
    pub fn u64(&mut self) -> Result<u64> {
        bald_binary_read::leb128::read_uleb128(self.bytes, &mut self.pos)
            .map_err(|e| anyhow::anyhow!("invalid u64 LEB128: {e:?}"))
    }
    #[inline]
    pub fn i64(&mut self) -> Result<i64> {
        bald_binary_read::leb128::read_sleb128(self.bytes, &mut self.pos)
            .map_err(|e| anyhow::anyhow!("invalid i64 LEB128: {e:?}"))
    }
    pub fn address(&mut self, memory64: bool) -> Result<u64> {
        if memory64 { self.u64() } else { self.u32().map(u64::from) }
    }
    pub fn blob(&mut self) -> Result<&'a [u8]> {
        let n = self.u32()?;
        self.take(n as usize)
    }
    /// One data segment's bytes, past its flags, memory index and offset
    /// expression, which are not checked further.
    pub fn data_segment(&mut self) -> Result<&'a [u8]> {
        let flags = self.u32()?;
        if flags == 2 {
            self.u32()?;
        }
        if flags != 1 {
            match self.byte()? {
                0x41 => {
                    self.i32()?;
                }
                0x42 => {
                    self.i64()?;
                }
                0x23 => {
                    self.u32()?;
                }
                _ => bail!("unsupported data segment offset"),
            }
            ensure!(self.byte()? == 0x0b, "invalid data segment offset");
        }
        self.blob()
    }
    pub fn name(&mut self) -> Result<String> {
        Ok(self.name_ref()?.to_owned())
    }
    pub fn name_ref(&mut self) -> Result<&'a str> {
        Ok(std::str::from_utf8(self.blob()?)?)
    }
}
pub fn uint(out: &mut Vec<u8>, n: u32) {
    bald_binary_write::write_uleb128(out, u64::from(n));
}

#[inline]
pub fn memory_type(out: &mut Vec<u8>, memory: bald_wasm_memory_policy::MemoryType) {
    let maximum = memory.maximum();
    let custom_page = memory.page() == bald_wasm_memory_policy::PageSize::Byte;
    uint(
        out,
        u32::from(maximum.is_some())
            | (u32::from(memory.shared()) << 1)
            | (u32::from(memory.memory64()) << 2)
            | (u32::from(custom_page) << 3),
    );
    bald_binary_write::write_uleb128(out, memory.initial());
    if let Some(maximum) = maximum {
        bald_binary_write::write_uleb128(out, maximum);
    }
    if custom_page {
        uint(out, 0);
    }
}
/// Canonical ULEB32 width without allocating or writing a temporary buffer.
#[inline]
pub fn uint_len(value: u32) -> usize {
    (32 - (value | 1).leading_zeros()).div_ceil(7) as usize
}
#[inline]
pub fn uint_bytes(value: u32) -> ([u8; 5], usize) {
    // Most function bodies need a single-byte size. Avoid constructing and
    // then patching all five bytes for that already canonical representation.
    if value < 0x80 {
        return ([value as u8, 0, 0, 0, 0], 1);
    }
    let len = uint_len(value);
    let mut bytes = [
        value as u8 | 0x80,
        (value >> 7) as u8 | 0x80,
        (value >> 14) as u8 | 0x80,
        (value >> 21) as u8 | 0x80,
        (value >> 28) as u8,
    ];
    bytes[len - 1] &= 0x7f;
    (bytes, len)
}
#[cfg(test)]
mod uint_header_tests {
    #[test]
    fn fixed_headers_match_canonical_encoder_at_every_width_boundary() {
        let mut values = vec![0, 1, u32::MAX];
        for bit in 1..32 {
            let value = 1u32 << bit;
            values.extend([value - 1, value, value + 1]);
        }
        let mut state = 37u32;
        for _ in 0..4096 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            values.push(state);
        }
        for value in values {
            let mut expected = Vec::new();
            super::uint(&mut expected, value);
            let (bytes, len) = super::uint_bytes(value);
            assert_eq!(&bytes[..len], expected);
            assert_eq!(super::uint_len(value), expected.len());
            assert_eq!(super::Reader::new(&bytes[..len]).u32().unwrap(), value);
        }
    }
}
pub fn sint(out: &mut Vec<u8>, n: i32) {
    bald_binary_write::write_sleb128(out, i64::from(n));
}
pub enum Pointer {
    Narrow(u32),
    Wide(u64),
}
impl Pointer {
    pub fn checked(value: u64, memory64: bool) -> Result<Self, std::num::TryFromIntError> {
        Ok(if memory64 { Self::Wide(value) } else { Self::Narrow(value.try_into()?) })
    }
    pub fn instruction(self, out: &mut Vec<u8>) {
        let (opcode, value) = match self {
            Self::Narrow(n) => (0x41, i64::from(n as i32)),
            Self::Wide(n) => (0x42, n as i64),
        };
        out.push(opcode);
        bald_binary_write::write_sleb128(out, value);
    }
    pub fn expression(self, out: &mut Vec<u8>) {
        self.instruction(out);
        out.push(0x0b);
    }
}
#[inline]
pub fn blob(out: &mut Vec<u8>, bytes: &[u8]) {
    uint(out, bytes.len().try_into().expect("wasm32 output length"));
    out.extend_from_slice(bytes);
}
#[inline]
pub fn name(out: &mut Vec<u8>, s: &str) {
    blob(out, s.as_bytes());
}
pub fn section(out: &mut Vec<u8>, id: u8, bytes: &[u8]) {
    out.push(id);
    blob(out, bytes);
}
/// A custom section to write, in pieces that need no joining first: debug
/// sections can be most of a module, and each whole copy counts.
pub struct Custom<'a> {
    pub name: &'a str,
    pieces: Vec<std::borrow::Cow<'a, [u8]>>,
    len: usize,
}
impl<'a> Custom<'a> {
    pub fn named(name: &'a str) -> Self {
        Self { name, pieces: Vec::new(), len: 0 }
    }
    /// Bytes so far, without the name.
    pub fn size(&self) -> usize {
        self.len
    }
    pub fn push(&mut self, piece: std::borrow::Cow<'a, [u8]>) {
        self.len += piece.len();
        self.pieces.push(piece);
    }
    pub fn replace(&mut self, bytes: &'a [u8]) {
        self.pieces.clear();
        self.len = 0;
        self.push(bytes.into());
    }
    /// What the section starts with: its ID, size and name.
    pub fn header(&self) -> Vec<u8> {
        let mut out = vec![0];
        let label = uint_len(self.name.len().try_into().expect("wasm32 output length")) + self.name.len();
        uint(&mut out, (label + self.len).try_into().expect("wasm32 output length"));
        name(&mut out, self.name);
        out
    }
    /// What follows the header.
    pub fn into_pieces(self) -> Vec<std::borrow::Cow<'a, [u8]>> {
        self.pieces
    }
    /// Write the section, freeing each piece once it is copied.
    pub fn write(self, out: &mut Vec<u8>) {
        out.extend(self.header());
        for piece in self.pieces {
            out.extend_from_slice(&piece);
        }
    }
    /// Grow `out` once for `sections`, and by no more than they need.
    pub fn reserve<'b>(out: &mut Vec<u8>, sections: impl Iterator<Item = &'b Self>)
    where
        'a: 'b,
    {
        out.reserve_exact(sections.map(|s| s.len + s.name.len() + 11).sum());
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn custom_pieces_write_one_section_without_spare_capacity() {
        for size in [0, 1, 126, 127, 128, 1 << 20] {
            let bytes = vec![7; size];
            let mut custom = Custom::named(".debug_info");
            custom.push(bytes.as_slice().into());
            custom.push(vec![9; size].into());
            assert_eq!(custom.size(), 2 * size);
            let mut out = vec![1, 2, 3];
            Custom::reserve(&mut out, [&custom].into_iter());
            let reserved = out.capacity();
            custom.write(&mut out);
            assert_eq!(out.capacity(), reserved);
            assert!(reserved <= out.len() + 16);
            let mut payload = Vec::new();
            name(&mut payload, ".debug_info");
            payload.extend_from_slice(&bytes);
            payload.extend(vec![9; size]);
            let mut expected = vec![1, 2, 3];
            section(&mut expected, 0, &payload);
            assert!(out == expected);
        }
    }
    #[test]
    fn short_i32_matches_general_decoder_and_cursor() {
        for first in 0..=255u8 {
            for second in 0..=255u8 {
                let bytes = [0xff, first, second, 0x80, 0x80, 0x78, 0];
                for size in 1..=bytes.len() {
                    let mut fast = Reader::new(&bytes[..size]);
                    let mut general = Reader::new(&bytes[..size]);
                    fast.pos = 1;
                    general.pos = 1;
                    let a = fast.i32().map_err(|e| e.to_string());
                    let b = general.i32_general().map_err(|e| e.to_string());
                    assert_eq!(a, b);
                    assert_eq!(fast.pos, general.pos);
                }
            }
        }
    }

    #[test]
    fn three_byte_i32_matches_general_sign_extension_and_cursor() {
        for first in [0x80, 0x81, 0xbf, 0xff] {
            for second in 0x80..=0xff {
                for third in 0..=255u8 {
                    let bytes = [first, second, third, 0x80, 0x78, 0];
                    for length in 2..=bytes.len() {
                        let mut fast = Reader::new(&bytes[..length]);
                        let mut general = Reader::new(&bytes[..length]);
                        assert_eq!(
                            fast.i32().map_err(|e| e.to_string()),
                            general.i32_general().map_err(|e| e.to_string())
                        );
                        assert_eq!(fast.pos, general.pos);
                    }
                }
            }
        }
    }

    #[test]
    fn short_u32_matches_general_decoder_and_cursor() {
        for first in 0..=255u8 {
            for second in 0..=255u8 {
                for third in [0x00, 0x7f, 0x80, 0xff] {
                    let bytes = [first, second, third, 0x80, 0x10, 0];
                    for size in 0..=bytes.len() {
                        let mut fast = Reader::new(&bytes[..size]);
                        let mut general = Reader::new(&bytes[..size]);
                        let a = fast.u32().map_err(|e| e.to_string());
                        let b = general.u32_general().map_err(|e| e.to_string());
                        assert_eq!(a, b);
                        assert_eq!(fast.pos, general.pos);
                    }
                }
            }
        }
    }

    #[test]
    fn leb_boundaries_and_overflow() {
        for n in [0, 1, 63, 64, 127, 128, u32::MAX] {
            let mut bytes = vec![];
            uint(&mut bytes, n);
            assert_eq!(Reader::new(&bytes).u32().unwrap(), n);
        }
        for n in [i32::MIN, -129, -128, -65, -64, -1, 0, 63, 64, i32::MAX] {
            let mut bytes = vec![];
            sint(&mut bytes, n);
            assert_eq!(Reader::new(&bytes).i32().unwrap(), n);
        }
        for bytes in [&[0x80][..], &[0xff, 0xff, 0xff, 0xff, 0x10], &[0x80, 0x80, 0x80, 0x80, 0x80]] {
            assert!(Reader::new(bytes).u32().is_err());
        }
        for bytes in [&[0x80][..], &[0xff, 0xff, 0xff, 0xff, 0x08], &[0x80, 0x80, 0x80, 0x80, 0x80]] {
            assert!(Reader::new(bytes).i32().is_err());
        }
    }
    #[test]
    fn checked_lengths_and_utf8() {
        assert!(Reader::new(&[0xff, 0xff, 0xff, 0xff, 0x0f]).blob().is_err());
        assert!(Reader::new(&[1, 0xff]).name().is_err());
        assert!(Reader::new(&[0]).take(usize::MAX).is_err());
    }
}
