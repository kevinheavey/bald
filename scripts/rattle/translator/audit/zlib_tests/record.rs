// Appended only to a private Rust test control.
use std::io::Write;

fn append(path: &str, seed: u32, data: &[u8], result: Option<u32>) {
    let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
    file.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
    file.write_all(&seed.to_le_bytes()).unwrap();
    file.write_all(data).unwrap();
    if let Some(crc) = result {
        file.write_all(&crc.to_le_bytes()).unwrap();
    }
}

pub fn bytes(data: &[u8], arg: u32) {
    append("arguments.bin", arg, data, None);
}

pub fn words(data: &[u16], arg: u16) {
    let words: Vec<u8> = data.iter().flat_map(|x| x.to_le_bytes()).collect();
    bytes(&words, arg.into());
}

pub struct Hasher {
    seed: u32,
    data: Vec<u8>,
    actual: crc32fast::Hasher,
}

impl Hasher {
    pub fn new_with_initial(seed: u32) -> Self {
        Self { seed, data: Vec::new(), actual: crc32fast::Hasher::new_with_initial(seed) }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.actual.update(data);
        self.data.extend_from_slice(data);
    }

    pub fn finalize(self) -> u32 {
        let result = self.actual.finalize();
        append("crc.bin", self.seed, &self.data, Some(result));
        result
    }
}
