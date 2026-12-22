#![forbid(unsafe_code)]
//! Which outputs hold relative words that are aligned only if the output is.

/// The outputs whose final address decides how a relative word is recorded:
/// one aligned less than a word, or placed by a script. They are counted
/// before layout knows any address, as if each started on a word boundary.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AddressDependence {
    /// One bit per output index, modulo 64: a clear bit is certain.
    outputs: u64,
    /// The count had an address to go by, not on a word boundary.
    displaced: bool,
}

impl AddressDependence {
    /// `output` holds such a word, counted with `output`'s address at
    /// `residue` past a word boundary.
    #[inline]
    pub fn add(&mut self, output: usize, residue: u64) {
        self.outputs |= 1 << (output % 64);
        self.displaced |= residue != 0;
    }

    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.outputs |= other.outputs;
        self.displaced |= other.displaced;
    }

    pub fn any(self) -> bool {
        self.outputs != 0
    }

    /// Whether a count made without addresses holds for outputs that far
    /// past a word boundary.
    pub fn holds_at(self, residues: &[u64]) -> bool {
        let hosts = |output: usize| self.outputs & 1 << (output % 64) != 0;
        !self.displaced && residues.iter().enumerate().all(|(output, &residue)| residue == 0 || !hosts(output))
    }
}

#[cfg(test)]
mod tests {
    use super::AddressDependence;

    #[test]
    fn only_outputs_with_such_words_need_a_word_boundary() {
        let mut found = AddressDependence::default();
        assert!(!found.any() && found.holds_at(&[4, 4]));
        found.add(1, 0);
        assert!(found.any());
        assert!(found.holds_at(&[4, 0, 2]));
        assert!(!found.holds_at(&[0, 4]));
        // Output 65 shares output 1's bit: assume the worst.
        let mut residues = [0; 66];
        residues[65] = 4;
        assert!(!found.holds_at(&residues));
        let mut other = AddressDependence::default();
        other.add(3, 4);
        found.merge(other);
        assert!(!found.holds_at(&[0; 4]));
    }
}
