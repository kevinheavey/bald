//! MT19937 with the integer seeding, high-bit draws and sampling conventions
//! of Python's random.Random. Existing campaign seeds are regression inputs.
use crate::Rng;

impl Rng {
    pub fn new(seed: u64) -> Self {
        let key = [seed as u32, (seed >> 32) as u32];
        let len = if key[1] == 0 { 1 } else { 2 };
        let mut mt = [0u32; 624];
        mt[0] = 19650218;
        for i in 1..624 {
            let x = mt[i - 1];
            mt[i] = (x ^ (x >> 30)).wrapping_mul(1812433253).wrapping_add(i as u32);
        }
        let mut i = 1;
        for step in 0..1247 {
            let x = mt[i - 1];
            let y = x ^ (x >> 30);
            mt[i] = if step < 624 {
                let j = step % len;
                (mt[i] ^ y.wrapping_mul(1664525)).wrapping_add(key[j]).wrapping_add(j as u32)
            } else {
                (mt[i] ^ y.wrapping_mul(1566083941)).wrapping_sub(i as u32)
            };
            i += 1;
            if i == 624 {
                mt[0] = mt[623];
                i = 1;
            }
        }
        mt[0] = 1 << 31;
        Self { mt, index: 624 }
    }
    fn word(&mut self) -> u32 {
        if self.index == 624 {
            for i in 0..624 {
                let x = (self.mt[i] & 0x80000000) | (self.mt[(i + 1) % 624] & 0x7fffffff);
                self.mt[i] = self.mt[(i + 397) % 624] ^ (x >> 1) ^ if x & 1 == 0 { 0 } else { 0x9908b0df };
            }
            self.index = 0;
        }
        let mut x = self.mt[self.index];
        self.index += 1;
        x ^= x >> 11;
        x ^= (x << 7) & 0x9d2c5680;
        x ^= (x << 15) & 0xefc60000;
        x ^ (x >> 18)
    }
    pub fn bits(&mut self, k: u32) -> u64 {
        assert!(k <= 64);
        match k {
            0 => 0,
            1..=32 => u64::from(self.word() >> (32 - k)),
            _ => u64::from(self.word()) | (u64::from(self.word() >> (64 - k)) << 32),
        }
    }
    pub fn random(&mut self) -> f64 {
        ((self.bits(27) << 26) + self.bits(26)) as f64 / 9007199254740992.0
    }
    pub fn chance(&mut self, p: f64) -> bool {
        self.random() < p
    }
    pub fn below(&mut self, n: usize) -> usize {
        assert!(n > 0);
        loop {
            let value = self.bits(usize::BITS - n.leading_zeros()) as usize;
            if value < n {
                return value;
            }
        }
    }
    pub fn int(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }
    pub fn pick<'a, T>(&mut self, values: &'a [T]) -> &'a T {
        &values[self.below(values.len())]
    }
    pub fn choice<T: Clone>(&mut self, values: &[T]) -> T {
        self.pick(values).clone()
    }
    pub fn shuffle<T>(&mut self, values: &mut [T]) {
        for i in (1..values.len()).rev() {
            values.swap(i, self.below(i + 1));
        }
    }
    pub fn sample<T: Clone>(&mut self, values: &[T], k: usize) -> Vec<T> {
        assert!(k <= values.len());
        let mut limit = 21;
        if k > 5 {
            let mut size = 1;
            while size < 3 * k {
                size *= 4;
            }
            limit += size;
        }
        if values.len() <= limit {
            let mut pool = values.to_vec();
            (0..k).map(|_| pool.swap_remove(self.below(pool.len()))).collect()
        } else {
            let mut seen = std::collections::HashSet::new();
            (0..k)
                .map(|_| {
                    loop {
                        let i = self.below(values.len());
                        if seen.insert(i) {
                            break values[i].clone();
                        }
                    }
                })
                .collect()
        }
    }
}
