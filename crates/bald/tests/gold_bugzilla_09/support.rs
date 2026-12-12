/// A section header of a 64-bit little-endian ELF file, with the file
/// position of the header itself (`at`) so tests can patch it.
pub struct Shdr64 {
    pub at: usize,
    pub kind: u32,
    pub flags: u64,
    pub offset: usize,
}

/// The section headers of a 64-bit little-endian ELF image.
pub fn elf64_sections(bytes: &[u8]) -> Vec<Shdr64> {
    let u16_at = |at: usize| u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap());
    let u32_at = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let u64_at = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let shoff = u64_at(0x28) as usize;
    let size = u16_at(0x3a) as usize;
    (0..u16_at(0x3c) as usize)
        .map(|i| {
            let at = shoff + i * size;
            Shdr64 { at, kind: u32_at(at + 4), flags: u64_at(at + 8), offset: u64_at(at + 24) as usize }
        })
        .collect()
}
