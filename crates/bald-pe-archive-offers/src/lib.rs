//! A filter of the names a link's archives offer (`ArchiveRecord::offers`):
//! incremental selection proofs drop names no archive offers, whose
//! definitions and references cannot change which members a link fetches.
//! A false positive only keeps a name as a dependency.

use twox_hash::XxHash3_64;

/// Two bits per name in a power-of-two table of at least eight bits per
/// name; empty when unknown, when every name counts as offered.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Offers(Vec<u64>);

fn bits(name: &[u8], words: usize) -> [usize; 2] {
    let hash = XxHash3_64::oneshot(name);
    let mask = words * 64 - 1;
    [hash as usize & mask, (hash >> 32) as usize & mask]
}

impl Offers {
    /// A filter of `names`, which may repeat.
    pub fn new<'a>(count: usize, names: impl IntoIterator<Item = &'a [u8]>) -> Self {
        let words = (count.max(64) * 8).next_power_of_two() / 64;
        let mut table = vec![0u64; words];
        for name in names {
            for bit in bits(name, words) {
                table[bit / 64] |= 1 << (bit % 64);
            }
        }
        Offers(table)
    }

    /// Whether the archives' names are known.
    pub fn known(&self) -> bool {
        !self.0.is_empty()
    }

    /// Whether `name` is certainly offered by no archive.
    pub fn absent(&self, name: &[u8]) -> bool {
        !self.0.is_empty() && bits(name, self.0.len()).iter().any(|&bit| self.0[bit / 64] >> (bit % 64) & 1 == 0)
    }
}

#[cfg(test)]
mod tests {
    use super::Offers;

    #[test]
    fn offered_names_are_never_absent() {
        let names: Vec<Vec<u8>> = (0..5000).map(|i| format!("offered{i}").into_bytes()).collect();
        let offers = Offers::new(names.len(), names.iter().map(Vec::as_slice));
        assert!(names.iter().all(|name| !offers.absent(name)));
        let absent = (0..5000).filter(|i| offers.absent(format!("other{i}").as_bytes())).count();
        assert!(absent > 4500, "{absent}");
        assert!(!Offers::default().absent(b"anything"));
    }
}
