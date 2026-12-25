use bald_pe_write_types::InputSectionRef;

/// Input sections that identical-code folding removed, each with the section
/// that represents it: in input order, so that a link that folds hundreds of
/// thousands need not hash them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Folds {
    rows: Vec<(InputSectionRef, InputSectionRef)>,
    /// Where each object's rows start, up to the last object with any, and
    /// where they all end.
    starts: Vec<usize>,
}

impl Folds {
    /// `rows`, whose removed sections ascend.
    pub fn new(rows: Vec<(InputSectionRef, InputSectionRef)>) -> Self {
        debug_assert!(rows.is_sorted_by(|a, b| a.0 < b.0));
        let objects = rows.last().map_or(0, |(removed, _)| removed.object().index() + 1);
        // One pass over the rows: searching them for each object misses the
        // caches at every step.
        let mut starts = Vec::with_capacity(objects + 1);
        for (at, (removed, _)) in rows.iter().enumerate() {
            while starts.len() <= removed.object().index() {
                starts.push(at);
            }
        }
        starts.push(rows.len());
        Self { rows, starts }
    }
    pub fn rows(&self) -> &[(InputSectionRef, InputSectionRef)] {
        &self.rows
    }
    pub fn into_rows(self) -> Vec<(InputSectionRef, InputSectionRef)> {
        self.rows
    }
    /// The rows of the sections removed from `object`.
    pub fn of_object(&self, object: usize) -> &[(InputSectionRef, InputSectionRef)] {
        match self.starts.get(object..object.saturating_add(2)) {
            Some(&[start, end]) => &self.rows[start..end],
            _ => &[],
        }
    }
    /// The section that represents `input`: itself unless it was removed.
    pub fn representative(&self, input: InputSectionRef) -> InputSectionRef {
        let rows = self.of_object(input.object().index());
        rows.binary_search_by_key(&input, |row| row.0).map_or(input, |at| rows[at].1)
    }
}

#[cfg(test)]
mod tests {
    use super::Folds;
    use bald_pe_write_types::InputSectionRef;

    #[test]
    fn lookups_find_each_object_s_removed_sections() {
        let at = InputSectionRef::from_indices_unchecked;
        let folds = Folds::new(vec![(at(1, 4), at(0, 2)), (at(1, 9), at(1, 3)), (at(3, 0), at(0, 2))]);
        assert_eq!([0, 1, 2, 3, 4, usize::MAX].map(|object| folds.of_object(object).len()), [0, 2, 0, 1, 0, 0]);
        assert_eq!(folds.representative(at(1, 9)), at(1, 3));
        assert_eq!(folds.representative(at(3, 0)), at(0, 2));
        for kept in [at(0, 2), at(1, 5), at(2, 0), at(3, 1), at(9, 9)] {
            assert_eq!(folds.representative(kept), kept);
        }
        assert!(Folds::default().of_object(0).is_empty() && Folds::new(Vec::new()).of_object(0).is_empty());
    }
}
