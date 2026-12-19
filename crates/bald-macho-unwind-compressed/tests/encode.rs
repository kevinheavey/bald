//! The compressed encoder against a decoder of both page kinds.

use bald_macho_unwind::UnwindEntry;
use bald_macho_unwind_compressed::{Counts, encode, folds, size_bound};


fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
fn half(bytes: &[u8], at: usize) -> usize {
    usize::from(u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap()))
}

/// (function offset, value) pairs: entries' encodings, or LSDAs.
type Pairs = Vec<(u32, u32)>;

/// Every (function offset, encoding) the table holds, its LSDAs, and its end.
fn decode(bytes: &[u8]) -> (Pairs, Pairs, u32) {
    let (common_at, common_count) = (word(bytes, 4) as usize, word(bytes, 8) as usize);
    let common: Vec<u32> = (0..common_count).map(|i| word(bytes, common_at + 4 * i)).collect();
    let (index_at, index_count) = (word(bytes, 20) as usize, word(bytes, 24) as usize);
    let mut entries = Vec::new();
    for page in 0..index_count - 1 {
        let first = word(bytes, index_at + 12 * page);
        let at = word(bytes, index_at + 12 * page + 4) as usize;
        let (entry_at, count) = (at + half(bytes, at + 4), half(bytes, at + 6));
        match word(bytes, at) {
            2 => entries.extend((0..count).map(|i| (word(bytes, entry_at + 8 * i), word(bytes, entry_at + 8 * i + 4)))),
            3 => {
                let locals_at = at + half(bytes, at + 8);
                for i in 0..count {
                    let value = word(bytes, entry_at + 4 * i);
                    let index = (value >> 24) as usize;
                    let encoding = if index < common.len() {
                        common[index]
                    } else {
                        word(bytes, locals_at + 4 * (index - common.len()))
                    };
                    entries.push((first + (value & 0x00ff_ffff), encoding));
                }
            }
            kind => panic!("page kind {kind}"),
        }
    }
    let sentinel = index_at + 12 * (index_count - 1);
    let (lsda_start, lsda_end) = (word(bytes, index_at + 8) as usize, word(bytes, sentinel + 8) as usize);
    let lsdas = (lsda_start..lsda_end).step_by(8).map(|at| (word(bytes, at), word(bytes, at + 4))).collect();
    (entries, lsdas, word(bytes, sentinel))
}

/// What unwinding finds at `address`: the encoding and LSDA of the
/// last entry at or before it.
fn lookup(entries: &[(u32, u32)], lsdas: &[(u32, u32)], address: u32) -> Option<(u32, Option<u32>)> {
    let at = entries.partition_point(|&(func, _)| func <= address).checked_sub(1)?;
    let (func, encoding) = entries[at];
    let lsda = lsdas.iter().find(|&&(f, _)| f == func).map(|&(_, lsda)| lsda);
    Some((encoding, lsda))
}

fn check(entries: &[UnwindEntry], x86: bool) {
    let end = entries.last().map_or(0, |entry| entry.func_off + 64);
    let blob = encode(entries, &[0x1000, 0x2000], end, x86).unwrap();
    let (decoded, lsdas, sentinel) = decode(&blob);
    assert_eq!(sentinel, end);
    let expected: Vec<(u32, u32)> = entries.iter().map(|entry| (entry.func_off, entry.encoding)).collect();
    let expected_lsdas: Vec<(u32, u32)> =
        entries.iter().filter_map(|entry| Some((entry.func_off, entry.lsda_off?))).collect();
    for (index, entry) in entries.iter().enumerate() {
        let next = entries.get(index + 1).map_or(end, |next| next.func_off);
        for address in [entry.func_off, entry.func_off + (next - entry.func_off) / 2, next - 1] {
            assert_eq!(
                lookup(&decoded, &lsdas, address),
                lookup(&expected, &expected_lsdas, address),
                "address {address:#x}"
            );
        }
    }
    // Entries that keep their own start are never folded away.
    for entry in entries.iter().filter(|entry| entry.lsda_off.is_some()) {
        assert!(decoded.iter().any(|&(func, _)| func == entry.func_off));
    }
    let mut runs = 0;
    let mut head: Option<&UnwindEntry> = None;
    for entry in entries {
        if head.is_none_or(|first| !folds(first, entry, x86)) {
            runs += 1;
            head = Some(entry);
        }
    }
    // As `bald_macho_unwind_write::bound` counts them: each DWARF
    // entry an encoding of its own.
    let dwarf = if x86 { 0x0400_0000 } else { 0x0300_0000 };
    let is_dwarf = |entry: &&UnwindEntry| entry.encoding & 0x0f00_0000 == dwarf;
    let mut distinct: Vec<u32> = entries.iter().filter(|e| !is_dwarf(e)).map(|entry| entry.encoding).collect();
    distinct.sort_unstable();
    distinct.dedup();
    let distinct_len = distinct.len() + entries.iter().filter(is_dwarf).count();
    let counts = Counts {
        runs,
        encodings: distinct_len,
        lsdas: expected_lsdas.len(),
        personalities: 2,
        span: u64::from(end - entries[0].func_off),
    };
    assert!(blob.len() <= size_bound(counts), "{} bytes over the bound {counts:?}", blob.len());
    assert_eq!(decoded.len(), runs);
}

/// A small deterministic generator: no dependency for a test.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn generate(rng: &mut Rng, count: usize, kinds: u64, dwarf_share: u64, gap: u64) -> Vec<UnwindEntry> {
    let mut at = 0x4000u32;
    (0..count)
        .map(|_| {
            at += 4 * (1 + rng.below(gap) as u32);
            let encoding = if rng.below(100) < dwarf_share {
                0x0300_0000 | rng.below(0x00ff_ffff) as u32
            } else if rng.below(10) == 0 {
                0
            } else {
                0x0400_0000 | rng.below(kinds) as u32
            };
            let lsda_off = (encoding != 0 && rng.below(8) == 0).then(|| at + 0x10_0000);
            let encoding = if lsda_off.is_some() { encoding | 0x4000_0000 } else { encoding };
            UnwindEntry { func_off: at, encoding, lsda_off }
        })
        .collect()
}

#[test]
fn compressed_tables_unwind_every_address_as_their_entries_do() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for (count, kinds, dwarf, gap) in [
        (1, 4, 0, 16),
        (600, 3, 0, 16),
        (5000, 40, 0, 64),
        (5000, 200, 0, 64),
        (5000, 400, 0, 64),
        (5000, 20, 90, 64),
        (3000, 20, 0, 1 << 16),
        (3000, 300, 10, 1 << 14),
    ] {
        let entries = generate(&mut rng, count, kinds, dwarf, gap);
        check(&entries, false);
        check(&entries, true);
    }
}

/// x86-64's stack-indirect frames read their own function's `sub`, and
/// an LSDA's offsets are from its function: neither folds.
#[test]
fn stack_indirect_and_lsda_entries_keep_their_starts() {
    let entries = [
        UnwindEntry { func_off: 0x100, encoding: 0x0300_0010, lsda_off: None },
        UnwindEntry { func_off: 0x200, encoding: 0x0300_0010, lsda_off: None },
        UnwindEntry { func_off: 0x300, encoding: 0x4100_0000, lsda_off: Some(0x9000) },
        UnwindEntry { func_off: 0x400, encoding: 0x4100_0000, lsda_off: Some(0x9010) },
        UnwindEntry { func_off: 0x500, encoding: 0x0100_0000, lsda_off: None },
        UnwindEntry { func_off: 0x600, encoding: 0x0100_0000, lsda_off: None },
    ];
    check(&entries, true);
    let (decoded, _, _) = decode(&encode(&entries, &[], 0x700, true).unwrap());
    assert_eq!(decoded.iter().map(|&(func, _)| func).collect::<Vec<_>>(), [0x100, 0x200, 0x300, 0x400, 0x500]);
    let (decoded, _, _) = decode(&encode(&entries, &[], 0x700, false).unwrap());
    assert_eq!(decoded.iter().map(|&(func, _)| func).collect::<Vec<_>>(), [0x100, 0x300, 0x400, 0x500]);
}
