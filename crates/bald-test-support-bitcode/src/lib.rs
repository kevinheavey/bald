//! Bitstream writers for tests of this reader and of its callers.

#[derive(Default)]
pub struct Writer {
    pub bytes: Vec<u8>,
    bit: usize,
}

impl Writer {
    /// A writer positioned after the `BC\xc0\xde` magic.
    pub fn bitcode() -> Self {
        Self { bytes: b"BC\xc0\xde".to_vec(), bit: 32 }
    }
    pub fn bits(&mut self, value: u64, width: usize) {
        for i in 0..width {
            if self.bit / 8 == self.bytes.len() {
                self.bytes.push(0);
            }
            self.bytes[self.bit / 8] |= (((value >> i) & 1) as u8) << (self.bit % 8);
            self.bit += 1;
        }
    }
    pub fn vbr<const WIDTH: usize>(&mut self, mut value: u64) {
        loop {
            let mut chunk = value & ((1 << (WIDTH - 1)) - 1);
            value >>= WIDTH - 1;
            if value != 0 {
                chunk |= 1 << (WIDTH - 1);
            }
            self.bits(chunk, WIDTH);
            if value == 0 {
                break;
            }
        }
    }
    pub fn align(&mut self) {
        while !self.bit.is_multiple_of(32) {
            self.bits(0, 1);
        }
    }
    pub fn block<const ID: u64>(&mut self, data: &[u8]) {
        self.bits(1, 2);
        self.vbr::<8>(ID);
        self.vbr::<4>(3);
        self.align();
        self.bits((data.len() / 4) as u64, 32);
        for byte in data {
            self.bits(u64::from(*byte), 8);
        }
    }
    /// Defines [literal record `CODE`, blob] with a `WIDTH`-bit abbrev ID.
    pub fn define_blob<const WIDTH: usize, const CODE: u64>(&mut self) {
        self.bits(2, WIDTH);
        self.vbr::<5>(2);
        self.bits(1, 1);
        self.vbr::<8>(CODE);
        self.bits(0, 1);
        self.bits(5, 3);
    }
    pub fn blob_record<const ABBREVIATION: u64>(&mut self, data: &[u8]) {
        self.bits(ABBREVIATION, 3);
        self.vbr::<6>(data.len() as u64);
        self.align();
        for byte in data {
            self.bits(u64::from(*byte), 8);
        }
        self.align();
    }
    pub fn set_bid(&mut self, id: u64) {
        self.bits(3, 3);
        self.vbr::<6>(1);
        self.vbr::<6>(1);
        self.vbr::<6>(id);
    }
    pub fn end(&mut self) {
        self.bits(0, 3);
        self.align();
    }
}

/// A block body holding one blob record through a local abbreviation.
pub fn blob(data: &[u8]) -> Vec<u8> {
    let mut w = Writer::default();
    w.define_blob::<3, 1>();
    w.blob_record::<4>(data);
    w.end();
    w.bytes
}

/// A one-module bitcode file carrying `table` as its IR symbol table over
/// `strings`.
pub fn bitcode_with_symtab(table: &[u8], strings: &[u8]) -> Vec<u8> {
    let mut file = Writer::bitcode();
    file.block::<8>(&[0; 4]);
    file.block::<25>(&blob(table));
    file.block::<23>(&blob(strings));
    file.bytes
}
