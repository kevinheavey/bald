//! Exercise production Own and Cursor in lockstep with the Lean allocator.
use bald_elf_replace_spans::{Own, cursor::Cursor};

struct Trial {
    own: Own,
    cursor: Cursor,
}

impl Trial {
    fn new(start: u64, capacity: u64) -> Self {
        let cursor = Cursor::new(start, 0, capacity).unwrap();
        println!("reset {start} {}", cursor.end());
        Self { own: Own::default(), cursor }
    }

    fn give(&mut self, kind: usize, start: u64, size: u64) {
        self.own.give(kind, start, size);
        println!("give {kind} {start} {size}");
    }

    fn query(&mut self, reverse: bool, bytes: bool, size: u64, align: u64) {
        let kinds = if reverse { [1, 0] } else { [0, 1] };
        let again = if bytes || size == 0 { None } else { self.own.take(&kinds, size, align) };
        let next = again.or_else(|| self.cursor.take(size, align).ok());
        let at = next.map_or_else(|| "-".into(), |v| v.to_string());
        println!("take {} {} {size} {align} {at} {}", kinds[0], u8::from(bytes), self.cursor.next());
    }
}

fn main() {
    let mut sparse = Trial::new(128, 12);
    for i in 0..64 {
        sparse.give(0, 257 + i * 32, 8);
    }
    // A fitting 65th candidate is unreachable until a removal clears the miss.
    sparse.give(0, 4096, 8);
    sparse.query(false, false, 8, 16);
    sparse.give(0, 64, 3);
    sparse.query(false, false, 8, 16);
    sparse.query(false, false, 8, 1);
    sparse.query(false, false, 8, 16);
    let mut miss = Trial::new(0, 0);
    miss.give(0, 1, 1);
    miss.query(false, false, 8, 1);
    miss.give(0, 32, 8);
    miss.query(false, false, 8, 1);
    for size in [15, 16, 17] {
        let mut t = Trial::new(0, 0);
        t.give(0, 16, 32);
        t.query(false, false, 32 - size, 1);
        t.query(false, false, size, 1);
        t.query(false, false, 2, 2);
        t.give(0, 256, 2);
        t.query(false, false, 2, 2);
    }

    let max = u64::MAX;
    for align in [0, 1, 2, 3, 6, 8, 17, 4096, 1 << 47, 1 << 63, max - 1, max] {
        for start in [0, 1, 31, 63, max - 33, max - 1, max] {
            for size in [0, 1, 2, 16, 32, 33, max] {
                let mut t = Trial::new(start, max - start);
                t.query(false, false, size, align);
                t.give(0, start, max - start);
                t.give(1, start, max);
                t.query(true, false, size, align);
            }
        }
    }

    let mut seed = 0x52bd_716a_3301_f769u64;
    let mut next = |modulus| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (seed >> 32) % modulus
    };
    for _ in 0..60 {
        let mut t = Trial::new(next(128), next(1024));
        for i in 0..128 {
            if next(4) == 0 {
                t.give(next(2) as usize, 8192 + 256 * i + next(64), next(129));
            }
            let q = (next(2) != 0, next(8) == 0, next(65), next(33));
            t.query(q.0, q.1, q.2, q.3);
            if next(8) == 0 {
                t.query(q.0, q.1, q.2, q.3);
            }
        }
    }
}
