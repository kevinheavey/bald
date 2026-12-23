use bald_address_domains::Lma;
use bald_layout_script_output::advance_cursor;
use bald_layout_script_regions::RegionChecks;
use bald_script_symbol_types::snapshots::{LoadAnchor, Overlay, Region};

fn main() {
    for origin in [0u64, 100, u64::MAX - 8] {
        for length in [0, 8, 16, u64::MAX] {
            for start in [0, origin.saturating_sub(1), origin, origin + 8, u64::MAX] {
                for size in [0, 1, 8, u64::MAX] {
                    for bits in 0..8 {
                        let mode = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
                        for rewind in [false, true] {
                            for defer in [false, true] {
                                let mut bank = Region { name: Default::default(), origin, length, cursor: origin + 4 };
                                let mut checks = RegionChecks::default();
                                checks.place(&mut bank, 0, b".m", (start, size), mode).unwrap();
                                if rewind {
                                    // Return to a valid cursor after a possible earlier failure.
                                    checks.place(&mut bank, 0, b".reset", (origin, 0), (true, false, mode.2)).unwrap();
                                }
                                let cur = bank.cursor;
                                let err = checks.finish(&[bank], defer, &Default::default()).is_err();
                                println!(
                                    "v {origin} {length} {start} {size} {bits} {} {} {cur} {}",
                                    u8::from(rewind),
                                    u8::from(defer),
                                    u8::from(err)
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    for seed in 0..64u64 {
        let mut state = Overlay::default();
        let mut dot = 0;
        for i in 0..16u64 {
            let vma = seed * 16;
            let lma = if i == 0 { 1024 } else { state.continuation_lma(vma, false) };
            let anchor = LoadAnchor { vma, lma: Lma::new(lma) };
            let size = (seed * 41 + i * 7) % 31;
            advance_cursor(&mut state, &mut dot, Some(2), (anchor, size), (true, false)).unwrap();
            println!("o {seed} {i} {lma} {dot} {}", state.lma);
        }
    }
}
