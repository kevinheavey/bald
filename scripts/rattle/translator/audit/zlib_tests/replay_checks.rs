// Test input only. The real QuickCheck macro is appended from the locked
// package. Its properties receive the very arguments that Rust evaluated.
pub trait Property {
    fn replay(self, data: &[u8], argument: u32) -> bool;
}

impl Property for fn(Vec<u8>) -> bool {
    fn replay(self, data: &[u8], argument: u32) -> bool {
        assert_eq!(argument, 0);
        self(data.to_vec())
    }
}

impl Property for fn(Vec<u8>, u32) -> bool {
    fn replay(self, data: &[u8], argument: u32) -> bool {
        self(data.to_vec(), argument)
    }
}

impl Property for fn(Vec<u16>, u16) -> bool {
    fn replay(self, data: &[u8], argument: u32) -> bool {
        assert_eq!(data.len() % 2, 0);
        assert!(argument <= u16::MAX as u32);
        let words = data.chunks_exact(2).map(|p| u16::from_le_bytes([p[0], p[1]])).collect();
        self(words, argument as u16)
    }
}

pub fn quickcheck<F: Copy + Property>(prop: F) {
    let records = std::fs::read("arguments.bin").unwrap();
    let mut input = &records[..];
    let mut count = 0u32;
    while !input.is_empty() {
        let n = u32::from_le_bytes(input[..4].try_into().unwrap()) as usize;
        let arg = u32::from_le_bytes(input[4..8].try_into().unwrap());
        assert!(prop.replay(&input[8..8 + n], arg));
        input = &input[8 + n..];
        count += 1;
    }
    assert!(count > 0);
    std::fs::write("replayed.bin", count.to_le_bytes()).unwrap();
}

// The additional configuration test records four actual choices for
// each DeflateConfig. Verify the size of each domain before replay.
pub trait Arbitrary: Clone + 'static {
    fn arbitrary(g: &mut Gen) -> Self;
}

pub struct Gen {
    choices: Vec<u8>,
    pos: usize,
}

impl Gen {
    pub fn new(size: usize) -> Self {
        assert_eq!(size, 100);
        Self { choices: std::fs::read("choices.bin").unwrap(), pos: 0 }
    }

    pub fn choose<'a, T>(&mut self, slice: &'a [T]) -> Option<&'a T> {
        assert_eq!(self.choices[self.pos] as usize, slice.len());
        let index = self.choices[self.pos + 1] as usize;
        self.pos += 2;
        slice.get(index)
    }
}
