//! Query the production fold decoder and overlap test at and around every boundary.
use bald_elf_replace_folds::Folds;
use bald_par::Par;
use std::collections::BTreeSet;
use std::path::PathBuf;

fn main() {
    let cache = PathBuf::from(std::env::args_os().nth(1).unwrap());
    let generation: [u8; 16] = std::fs::read(&cache).unwrap()[44..60].try_into().unwrap();
    let side = std::fs::read(cache.with_file_name("cache.elf-folds")).unwrap();
    let word = |at: usize| u64::from_le_bytes(side[at..at + 8].try_into().unwrap());
    let mut points = BTreeSet::from([0, 1, u64::MAX - 1, u64::MAX]);
    for i in 0..usize::try_from(word(24)).unwrap() {
        let start = word(40 + 16 * i);
        let size = word(48 + 16 * i);
        for p in [start, start.saturating_add(size.max(1))] {
            points.extend([p.saturating_sub(1), p, p.saturating_add(1)]);
        }
    }
    Par::enter(move |par| {
        let folds = Folds::read(par, &cache, &generation).unwrap().unwrap();
        let mut stale = generation;
        stale[0] ^= 1;
        assert!(Folds::read(par, &cache, &stale).is_err());
        for &start in &points {
            let mut sizes = BTreeSet::from([0, 1, 2, u64::MAX]);
            sizes.extend(points.range(start..).map(|end| end - start));
            for size in sizes {
                println!("{start} {size} {}", u8::from(folds.holds(start, size)));
            }
        }
    });
}
