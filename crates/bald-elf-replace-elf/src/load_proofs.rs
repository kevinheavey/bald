use super::{Elf, Header, Segment};
use bald_elf_types::{PF_R, PF_W, PF_X, PT_LOAD};

// The patch writer serializes each Segment. The next relink parses the
// resulting image and maps every relocation site back to a file offset.
#[kani::proof]
#[kani::unwind(4)]
fn emitted_loads_map_file_bytes_and_exclude_bss() {
    let base = (u64::from(kani::any::<u32>()) + 1) << 12;
    let (data_bytes, zero_bytes): (u8, u8) = kani::any();
    let data_bytes = u64::from(data_bytes & 15) + 1;
    let zero_bytes = u64::from(zero_bytes & 15) + 1;
    let writable = base + 4096 + 200;
    let code =
        Segment { kind: PT_LOAD, flags: PF_R | PF_X, vaddr: base, offset: 0, filesz: 200, memsz: 200, align: 4096 };
    let data = Segment {
        kind: PT_LOAD,
        flags: PF_R | PF_W,
        vaddr: writable,
        offset: 200,
        filesz: data_bytes,
        memsz: data_bytes + zero_bytes,
        align: 4096,
    };
    let mut image = [0u8; 216];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16] = 2;
    image[18] = 62;
    image[20] = 1;
    image[24..32].copy_from_slice(&(base + 176).to_le_bytes());
    image[32] = 64;
    image[52] = 64;
    image[54] = 56;
    image[56] = 2;
    image[64..120].copy_from_slice(&code.encode());
    image[120..176].copy_from_slice(&data.encode());
    // Check the wire format independently, including physical addresses,
    // which the patch reader otherwise has no need to retain.
    for (ph, flags, offset, addr, filesz, memsz) in
        [(64, 5, 0, base, 200, 200), (120, 6, 200, writable, data_bytes, data_bytes + zero_bytes)]
    {
        let word = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
        assert_eq!(word(ph), 1 | (flags << 32));
        assert_eq!(word(ph + 8), offset);
        assert_eq!(word(ph + 16), addr);
        assert_eq!(word(ph + 24), addr);
        assert_eq!(word(ph + 32), filesz);
        assert_eq!(word(ph + 40), memsz);
        assert_eq!(word(ph + 48), 4096);
    }
    // Supply the known table shape and run the parser's actual record reader.
    let segments = vec![Segment::read(&image, 64).unwrap(), Segment::read(&image, 120).unwrap()];
    let parsed = Elf {
        data: &image,
        header: Header { kind: 2, machine: 62, phoff: 64, shoff: 0, phnum: 2, shstrndx: 0 },
        sections: Vec::new(),
        segments,
        extended: None,
    };
    assert!(parsed.segments[0] == code && parsed.segments[1] == data);
    let address: u64 = kani::any();
    let expected = if (base..base + 200).contains(&address) {
        Some(address - base)
    } else if (writable..writable + data_bytes).contains(&address) {
        Some(200 + address - writable)
    } else {
        None
    };
    assert_eq!(parsed.offset_of(address), expected);
    kani::cover!(address == writable + data_bytes, "first BSS byte has no file offset");
    kani::cover!(address == writable + data_bytes - 1, "last initialized byte has a file offset");
}

impl<'a> Elf<'a> {
    // The table bounds, count and section absence are fixed. Keep the
    // actual little-endian segment readers and the resulting vector.
    pub fn observed_pair(data: &'a [u8]) -> Option<Self> {
        Some(Self {
            data,
            header: Header { kind: 3, machine: 62, phoff: 64, shoff: 0, phnum: 2, shstrndx: 0 },
            segments: vec![Segment::read(data, 64)?, Segment::read(data, 120)?],
            sections: Vec::new(),
            extended: None,
        })
    }
}
