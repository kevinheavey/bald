//! Exercise the exact production owner on both sides of the ABI.
use bald_elf_relr::{WordSize, encode};
mod owner;

struct EntrySize(u64);

impl EntrySize {
    fn bytes(self) -> u64 {
        self.0
    }
}

fn observe(mode: u64, mut sites: Vec<u64>) {
    let width = if mode == 0 { 4 } else { 8 };
    let mut original = sites.clone();
    let golden = encode(&mut original, if width == 4 { WordSize::Four } else { WordSize::Eight });
    let actual = owner::Encoded::encode(&mut sites, EntrySize(width));
    assert_eq!(sites, original);
    assert_eq!(actual.len(), golden.len());
    assert_eq!(actual.is_empty(), golden.is_empty());
    assert_eq!(actual.as_ref(), golden);
    drop(sites);
    assert_eq!(actual.as_ref(), golden);
}

fn main() {
    cases();
    let pending = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for i in 0..4 {
            workers.push(scope.spawn(move || {
                let mut output = Vec::new();
                for j in 0..64 {
                    let mut sites: Vec<u64> = (0..j * 4096).rev().map(|k| (k * 8 + i * 4096) as u64).collect();
                    let mut golden = sites.clone();
                    let table = owner::Encoded::encode(&mut sites, EntrySize(8));
                    let words = encode(&mut golden, WordSize::Eight);
                    assert_eq!(sites, golden);
                    assert_eq!(table.as_ref(), words);
                    output.push((table, words));
                }
                output
            }));
        }
        workers.into_iter().flat_map(|worker| worker.join().unwrap()).collect::<Vec<_>>()
    });
    assert_eq!(pending.len(), 256);
    // Producers have all exited. Check shared borrows, then release every
    // allocation from a different thread than the one that made it.
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                for (words, golden) in &pending {
                    assert_eq!(words.as_ref(), golden);
                }
            });
        }
    });
    drop(pending);
    println!("sorted input, encoded words and 256 cross-thread releases matched");
}
