//! Distinct-key estimate for reserving large hash tables, after mold's
//! HyperLogLog sizing; estimates never determine identity.
use std::sync::atomic::{AtomicU8, Ordering};

const REGISTERS: usize = 512;

/// One shared sketch per set. Flat storage keeps the hot insert path to
/// one register index and one bounds check, even with many output names.
pub struct AtomicSketches(Box<[AtomicU8]>);

impl AtomicSketches {
    pub fn new(sets: usize) -> Self {
        let count = sets.checked_mul(REGISTERS).expect("too many cardinality sketches");
        Self((0..count).map(|_| AtomicU8::new(0)).collect())
    }

    #[inline]
    pub fn insert(&self, set: usize, hash: u64) {
        let (index, value) = Cardinality::register_of(hash);
        let register = &self.0[set * REGISTERS + index];
        // Most offers to a populated sketch need only a shared read.
        if register.load(Ordering::Relaxed) < value {
            register.fetch_max(value, Ordering::Relaxed);
        }
    }

    /// Call after the scan's writers have joined.
    #[inline]
    pub fn snapshot(&self, set: usize) -> Cardinality {
        let registers = &self.0[set * REGISTERS..][..REGISTERS];
        Cardinality::from_registers(std::array::from_fn(|i| registers[i].load(Ordering::Relaxed)))
    }
}

#[derive(Clone)]
pub struct Cardinality {
    registers: [u8; REGISTERS],
}
impl Default for Cardinality {
    fn default() -> Self {
        Self { registers: [0; REGISTERS] }
    }
}
impl Cardinality {
    /// The register a hash updates and the value it offers.
    #[inline]
    pub fn register_of(mut hash: u64) -> (usize, u8) {
        // Fx hashes need avalanching for cardinality estimation, particularly
        // after the caller partitions fragments on a fixed set of hash bits.
        hash = (hash ^ (hash >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        hash = (hash ^ (hash >> 27)).wrapping_mul(0x94d049bb133111eb);
        hash ^= hash >> 31;
        ((hash as usize) & (REGISTERS - 1), (hash | (REGISTERS as u64 - 1)).leading_zeros() as u8 + 1)
    }

    #[inline]
    pub fn insert(&mut self, hash: u64) {
        let (index, value) = Self::register_of(hash);
        let register = &mut self.registers[index];
        *register = (*register).max(value);
    }

    pub fn from_registers(registers: [u8; REGISTERS]) -> Self {
        Self { registers }
    }
    pub fn capacity(&self) -> usize {
        let zero = self.registers.iter().filter(|&&r| r == 0).count();
        let sum: f64 = self
            .registers
            .iter()
            // 2^-r is normal and exactly representable for every u8, even
            // registers supplied through from_registers. Construct its biased
            // exponent directly instead of exponentiating 512 times.
            .map(|&r| f64::from_bits((1023 - u64::from(r)) << 52))
            .sum();
        let estimate = (0.7213 / (1.0 + 1.079 / 512.0)) * 512.0 * 512.0 / sum;
        let estimate = if estimate <= 2.5 * 512.0 && zero != 0 { 512.0 * ln(512.0 / zero as f64) } else { estimate };
        // Leave room for estimator error; the table still grows on demand.
        (estimate * 1.1).ceil() as usize
    }
}
/// The natural logarithm of `x` in [1, 512], to a few ulps. `f64::ln` would
/// make every glibc start of the linker load libm.so.6 (~80 us of CPU before
/// `main`); a test checks every capacity it decides against `f64::ln`'s.
fn ln(x: f64) -> f64 {
    debug_assert!((1.0..=512.0).contains(&x));
    // x = m * 2^e with m in [sqrt(1/2), sqrt(2)), then
    // ln(m) = 2 atanh(s) = 2 (s + s^3/3 + s^5/5 + ...) with s = (m-1)/(m+1).
    let bits = x.to_bits();
    let mut exponent = ((bits >> 52) & 0x7ff) as i32 - 1023;
    let mut m = f64::from_bits((bits & ((1 << 52) - 1)) | (1023 << 52));
    if m > std::f64::consts::SQRT_2 {
        m *= 0.5;
        exponent += 1;
    }
    let s = (m - 1.0) / (m + 1.0);
    let s2 = s * s;
    // |s| <= 0.172, so the 13th odd term is below 2^-60.
    let series = (1..=12).rev().fold(0.0, |sum, k| (sum + 1.0 / f64::from(2 * k + 1)) * s2);
    f64::from(exponent) * std::f64::consts::LN_2 + 2.0 * s * (1.0 + series)
}
#[cfg(test)]
mod tests {
    use super::{AtomicSketches, Cardinality};
    use std::hash::Hasher;

    #[test]
    fn concurrent_maxima_match_serial_registers_and_keep_sets_separate() {
        let shared = AtomicSketches::new(3);
        let mut serial = [Cardinality::default(), Cardinality::default(), Cardinality::default()];
        std::thread::scope(|scope| {
            for worker in 0..4 {
                let shared = &shared;
                scope.spawn(move || {
                    for i in (worker..65536).step_by(4) {
                        shared.insert(0, i % 17);
                        shared.insert(2, i);
                    }
                });
            }
            for i in 0..65536 {
                serial[0].insert(i % 17);
                serial[2].insert(i);
            }
        });
        for (set, expected) in serial.iter().enumerate() {
            assert_eq!(shared.snapshot(set).registers, expected.registers);
        }
    }

    #[test]
    fn duplicates_and_distinct_streams() {
        for n in [0, 1, 100, 10_000, 100_000] {
            let mut sketch = Cardinality::default();
            for value in 0..n {
                let mut h = rustc_hash::FxHasher::default();
                h.write_u64(value);
                for _ in 0..3 {
                    sketch.insert(h.finish());
                }
            }
            let estimate = sketch.capacity();
            if n == 0 {
                assert_eq!(estimate, 0);
            } else {
                assert!((n as f64 * 0.8..=n as f64 * 1.3 + 1.0).contains(&(estimate as f64)), "{n}: {estimate}");
            }
        }
    }
    #[test]
    fn shard_conditioned_hashes_keep_useful_estimates() {
        let mut sketches = vec![Cardinality::default(); 32];
        let mut counts = [0usize; 32];
        for value in 0..100_000u64 {
            let mut h = rustc_hash::FxHasher::default();
            h.write(format!("debug::Type<{value}>::method").as_bytes());
            let hash = h.finish();
            let shard = (hash >> 32) as usize & 31;
            counts[shard] += 1;
            sketches[shard].insert(hash);
            sketches[shard].insert(hash);
        }
        for (sketch, count) in sketches.iter().zip(counts) {
            let estimate = sketch.capacity();
            assert!((count * 8 / 10..=count * 13 / 10).contains(&estimate), "{count}: {estimate}");
        }
    }

    #[test]
    fn capacities_match_exponentiation_for_full_register_range() {
        let reference = |registers: &[u8; 512]| {
            let zero = registers.iter().filter(|&&r| r == 0).count();
            let sum: f64 = registers.iter().map(|&r| 2f64.powi(-i32::from(r))).sum();
            let estimate = (0.7213 / (1.0 + 1.079 / 512.0)) * 512.0 * 512.0 / sum;
            let estimate =
                if estimate <= 2.5 * 512.0 && zero != 0 { 512.0 * (512.0 / zero as f64).ln() } else { estimate };
            (estimate * 1.1).ceil() as usize
        };
        for value in 0..=255 {
            let mut registers = [value; 512];
            assert_eq!(Cardinality::from_registers(registers).capacity(), reference(&registers));
            registers[0] = 0;
            assert_eq!(Cardinality::from_registers(registers).capacity(), reference(&registers));
        }
        // The logarithm only decides capacities with zero registers; check
        // every count of them at every estimate the correction applies to.
        for zero in 1..=512 {
            assert_eq!(
                (512.0 * super::ln(512.0 / zero as f64) * 1.1).ceil(),
                (512.0 * (512.0 / zero as f64).ln() * 1.1).ceil(),
                "{zero} zero registers"
            );
            assert!((super::ln(512.0 / zero as f64) - (512.0 / zero as f64).ln()).abs() <= 32.0 * f64::EPSILON);
        }
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        for case in 0..1024 {
            let registers = std::array::from_fn(|i| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                // Include sparse sketches and the small-range correction's
                // transition, as well as arbitrary caller-supplied bytes.
                if i < case % 513 { 0 } else { (seed % (1 + case % 256) as u64) as u8 }
            });
            assert_eq!(Cardinality::from_registers(registers).capacity(), reference(&registers), "case={case}");
        }
    }
}
