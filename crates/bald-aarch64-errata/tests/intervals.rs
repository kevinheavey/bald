use bald_aarch64_errata::{scan_835769, scan_843419};

#[test]
fn malformed_and_extreme_code_intervals_are_empty() {
    let bytes = [0u8; 16];
    for start in [17, 1024, usize::MAX - 7, usize::MAX] {
        for end in [0, 16, usize::MAX] {
            scan_835769(&bytes, start, end, |_| panic!("outside code"));
            scan_843419(&bytes, 0xff8, start, end, |_, _| panic!("outside code"));
        }
    }
}

#[test]
fn complete_windows_cannot_cross_code_data_boundaries() {
    let mut bytes = Vec::new();
    for word in [0xf940_03e5u32, 0x9b03_1040] {
        bytes.extend(word.to_le_bytes());
    }
    let mut found = Vec::new();
    scan_835769(&bytes, 0, 8, |at| found.push(at));
    assert_eq!(found, [4]);
    for boundary in 1..8 {
        scan_835769(&bytes, 0, boundary, |_| panic!("crossed code end"));
        scan_835769(&bytes, boundary, 8, |_| panic!("borrowed previous word"));
    }
    bytes.clear();
    for word in [0x9000_0000u32, 0xf940_0021, 0xf940_0002, 0xd503_201f] {
        bytes.extend(word.to_le_bytes());
    }
    for address in [0xff8, 0xffc] {
        let mut found = Vec::new();
        scan_843419(&bytes, address, 0, 12, |a, b| found.push((a, b)));
        assert_eq!(found, [(0, 8)]);
        for end in 0..12 {
            scan_843419(&bytes, address, 0, end, |_, _| panic!("short window {end}"));
        }
        for boundary in 4..12 {
            scan_843419(&bytes, address, boundary, 16, |_, _| panic!("borrowed a data word"));
        }
    }
}

/// Every arrangement of the instructions that matter around a page's end,
/// cut off at every length and started at every word, against a scan that
/// looks at each ADRP's own window.
#[test]
fn every_short_code_range_agrees_with_a_plain_scan() {
    const ADRP: u32 = 0x9000_0000; // adrp x0, 0
    const LOAD: u32 = 0xf940_0021; // ldr x1, [x1]
    const LAST: u32 = 0xf940_0002; // ldr x2, [x0]
    const NOP: u32 = 0xd503_201f;
    const BRANCH: u32 = 0x1400_0001;
    const POOL: [u32; 5] = [ADRP, LOAD, LAST, NOP, BRANCH];
    for pick in 0..POOL.len().pow(6) {
        let words: [u32; 6] = std::array::from_fn(|at| POOL[pick / POOL.len().pow(at as u32) % POOL.len()]);
        if words.iter().all(|word| *word != ADRP) {
            continue;
        }
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        for address in [0xff4, 0xff8, 0xffc] {
            for (first, last) in [(0, 6), (0, 5), (0, 4), (0, 3), (1, 6), (1, 5), (1, 4), (2, 6)] {
                let code = &words[first..last];
                let mut expected = Vec::new();
                for (at, window) in (0..code.len()).map(|at| (at, &code[at..])) {
                    let offset = 4 * (first + at);
                    if window[0] != ADRP || (address + offset as u64) & 0xfff < 0xff8 {
                        continue;
                    }
                    // LAST is a load too, and neither writes x0.
                    match window[1..] {
                        [LOAD | LAST, LAST, ..] => expected.push((offset, offset + 8)),
                        [LOAD | LAST, third, LAST, ..] if third != BRANCH => expected.push((offset, offset + 12)),
                        _ => {}
                    }
                }
                let mut found = Vec::new();
                scan_843419(&bytes, address, 4 * first, 4 * last, |adrp, load| found.push((adrp, load)));
                assert_eq!(found, expected, "{words:x?}[{first}..{last}] at {address:#x}");
            }
        }
    }
}

/// `ldr q0` writes no general register, so the ADRP's x0 is still live.
#[test]
fn only_a_general_register_load_overwrites_the_adrp() {
    for (second, affected) in [
        (0x3dc0_0060u32, true), // ldr q0, [x3]
        (0xfd40_0060, true),    // ldr d0, [x3]
        (0x5c00_0060, true),    // ldr d0, .+12
        (0xf940_0060, false),   // ldr x0, [x3]
        (0x5800_0060, false),   // ldr x0, .+12
        (0x3cc1_0400, false),   // ldr q0, [x0], #16
    ] {
        let bytes: Vec<u8> = [0x9000_0000, second, 0xf940_0002].into_iter().flat_map(u32::to_le_bytes).collect();
        let mut found = Vec::new();
        scan_843419(&bytes, 0xff8, 0, 12, |adrp, load| found.push((adrp, load)));
        assert_eq!(found, if affected { vec![(0, 8)] } else { Vec::new() }, "{second:#x}");
    }
}
