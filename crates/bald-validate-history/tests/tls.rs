#![forbid(unsafe_code)]

// Test the transfer decision on decoded records. The dynamic generator
// also replays this path through the ELF reader and the content checks.
use bald_validate_elf::{Elf, ReadError, Section, Segment};
use bald_validate_history::tls::prefix;

const BASE: u64 = 0x40_0000;
const START: usize = 4096;
const GOT: usize = START + 64;
const TOP: usize = GOT + 16384;
const LIMIT: usize = TOP + 128;

fn records(bytes: &[u8], at: usize, len: usize) -> Elf<'_> {
    let section = |name, offset: usize, size: usize, kind, flags| Section {
        name,
        kind,
        flags,
        addr: BASE + offset as u64,
        offset: offset as u64,
        size: size as u64,
        align: 8,
        entsize: 0,
        info: 0,
        link: 0,
        data: &bytes[offset..offset + size],
    };
    let load = Segment {
        kind: 1,
        flags: 6,
        offset: START as u64,
        vaddr: BASE + START as u64,
        filesz: (LIMIT - START) as u64,
        memsz: (LIMIT - START) as u64,
        align: 4096,
    };
    let stop = if at == START { TOP } else { at };
    Elf {
        kind: 3,
        entry: 0x1000,
        phoff: 64,
        symbols: vec![],
        relas: vec![],
        sections: vec![
            section(b".dynamic", START + 32, 32, 6, 3),
            section(b".got", GOT, stop - GOT, 1, 3),
            section(b".tdata", at, len, 1, 0x403),
        ],
        segments: vec![load, Segment { kind: 0x6474_e552, flags: 4, ..load }],
    }
}

#[test]
fn each_move_protects_every_older_initializer() {
    let mut old = vec![0; LIMIT];
    old[START..START + 8].fill(42);
    let mut prior = (START, 8);
    let mut retired = Vec::new();
    for (at, len, value) in [(TOP - 8, 8, 13), (TOP - 16, 3, 5), (TOP - 16, 3, 7), (TOP - 48, 16, 9)] {
        let before = records(&old, prior.0, prior.1);
        let mut bytes = old.clone();
        bytes[at..at + len].fill(value);
        let current = records(&bytes, at, len);
        let previous = Some((&before, old.as_slice()));
        assert_eq!(prefix(&current, &bytes, previous).unwrap(), Some((BASE + START as u64, 32)));
        assert!(matches!(prefix(&current, &bytes, None), Err(ReadError::Unsupported(_))));
        if at != prior.0 {
            retired.push(prior);
        }
        let mut damaged = bytes.clone();
        let stale = retired.iter().flat_map(|&(pos, size)| pos..pos + size);
        for i in stale.chain([at - 1, at + len, LIMIT - 1]) {
            damaged[i] ^= 1;
            let bad = records(&damaged, at, len);
            assert!(matches!(prefix(&bad, &damaged, previous), Err(ReadError::Malformed(_))), "{i}");
            damaged[i] ^= 1;
        }
        assert!(prefix(&current, &bytes, Some((&before, &old[..LIMIT - 1]))).is_err());
        assert!(prefix(&current, &bytes[..LIMIT - 1], previous).is_err());
        let mut shifted = records(&bytes, at, len);
        shifted.sections[2].offset += 1;
        assert!(
            matches!(prefix(&shifted, &bytes, previous), Err(ReadError::Malformed(msg)) if msg.contains("moved TLS mapping"))
        );
        prior = (at, len);
        old = bytes;
    }
}
