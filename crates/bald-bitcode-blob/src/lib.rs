//! Append standard blob blocks; never rewrite or re-encode module bodies.
use anyhow::{Result, ensure};
struct Writer {
    data: Vec<u8>,
    bit: usize,
}
impl Writer {
    fn bits<const WIDTH: usize>(&mut self, value: u64) {
        for i in 0..WIDTH {
            if self.bit / 8 == self.data.len() {
                self.data.push(0);
            }
            self.data[self.bit / 8] |= (((value >> i) & 1) as u8) << (self.bit % 8);
            self.bit += 1;
        }
    }
    fn vbr<const WIDTH: usize>(&mut self, mut value: usize) {
        let limit = 1 << (WIDTH - 1);
        loop {
            let rest = value >> (WIDTH - 1);
            self.bits::<WIDTH>(((value & (limit - 1)) | if rest != 0 { limit } else { 0 }) as u64);
            if rest == 0 {
                break;
            }
            value = rest;
        }
    }
    fn align(&mut self) {
        while !self.bit.is_multiple_of(32) {
            self.bits::<1>(0);
        }
    }
    fn blob<const ID: usize>(&mut self, bytes: &[u8]) -> Result<()> {
        self.bits::<2>(1);
        self.vbr::<8>(ID);
        self.vbr::<4>(3);
        self.align();
        let length = self.data.len();
        self.bits::<32>(0);
        let begin = self.data.len();
        self.bits::<3>(2);
        self.vbr::<5>(2); // DEFINE_ABBREV, two operands
        self.bits::<1>(1);
        self.vbr::<8>(1); // literal record code 1
        self.bits::<1>(0);
        self.bits::<3>(5); // blob
        self.bits::<3>(4);
        self.vbr::<6>(bytes.len());
        self.align();
        self.data.extend_from_slice(bytes);
        self.bit += bytes.len() * 8;
        self.align();
        self.bits::<3>(0);
        self.align();
        let words = u32::try_from((self.data.len() - begin) / 4)?;
        self.data[length..length + 4].copy_from_slice(&words.to_le_bytes());
        Ok(())
    }
}
pub fn append(data: &[u8], symbols: &[u8], strings: &[u8]) -> Result<Vec<u8>> {
    ensure!(data.len().is_multiple_of(4), "unaligned bitcode file extent");
    let mut writer = Writer { data: data.to_vec(), bit: data.len() * 8 };
    writer.blob::<25>(symbols)?;
    writer.blob::<23>(strings)?;
    Ok(writer.data)
}
