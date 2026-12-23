//! The CIE of each FDE in one input section.

/// CIEs by their offset in the section.
pub trait Table<C> {
    fn find(&self, offset: u32) -> Option<C>;
}

/// The first and the last CIE that the walk has met: most FDEs name one of them.
pub struct Near<C> {
    pub first: Option<(u32, C)>,
    pub last: Option<(u32, C)>,
}

impl<C: Copy> Near<C> {
    #[inline]
    pub fn add(&mut self, offset: u32, cie: C) {
        if self.first.is_none() {
            self.first = Some((offset, cie));
        }
        self.last = Some((offset, cie));
    }

    /// The CIE at `offset`, from the table only if it is neither of the two.
    #[inline]
    pub fn find<T: Table<C>>(&self, table: &T, offset: u32) -> Option<C> {
        if let Some((at, cie)) = self.first
            && at == offset
        {
            return Some(cie);
        }
        if let Some((at, cie)) = self.last
            && at == offset
        {
            return Some(cie);
        }
        table.find(offset)
    }
}

/// The offset of the CIE that an FDE at `pos` names by `pointer`, which counts
/// back from the field that holds it.
#[inline]
pub const fn owner(pos: u32, pointer: u32) -> Option<u64> {
    let field = pos as u64 + 4;
    if pointer as u64 <= field { Some(field - pointer as u64) } else { None }
}

/// The number of a CIE that no FDE names.
pub const DEAD: u32 = u32::MAX;

/// The records of one section. An FDE names its CIE by number.
pub trait Owned {
    fn count(&self) -> usize;
    fn cie(&self, record: usize) -> Option<u32>;
}

/// Number the CIEs that some FDE names from 0 on, and mark the others [`DEAD`].
/// All of `numbers` are [`DEAD`] before.
pub fn renumber<R: Owned>(records: &R, numbers: &mut [u32]) {
    let count = records.count();
    let mut record = 0;
    while record < count {
        if let Some(cie) = records.cie(record) {
            numbers[cie as usize] = 0;
        }
        record += 1;
    }
    let mut next = 0;
    let mut cie = 0;
    while cie < numbers.len() {
        if numbers[cie] == 0 {
            numbers[cie] = next;
            next += 1;
        }
        cie += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Owned for &[Option<u32>] {
        fn count(&self) -> usize {
            self.len()
        }
        fn cie(&self, record: usize) -> Option<u32> {
            self[record]
        }
    }

    impl Table<u8> for Option<(u32, u8)> {
        fn find(&self, offset: u32) -> Option<u8> {
            self.filter(|cie| cie.0 == offset).map(|cie| cie.1)
        }
    }

    #[test]
    fn dead_cies_leave_no_number() {
        let mut numbers = [DEAD; 4];
        renumber(&&[None, Some(3), None, Some(1), Some(3)][..], &mut numbers);
        assert_eq!(numbers, [DEAD, 0, DEAD, 1]);
    }

    #[test]
    fn an_fde_finds_its_cie() {
        let mut near = Near { first: None, last: None };
        near.add(0, 1);
        near.add(24, 2);
        near.add(48, 3);
        let table = Some((24, 2));
        assert_eq!([0, 24, 48, 72].map(|at| near.find(&table, at)), [Some(1), Some(2), Some(3), None]);
        assert_eq!([(24, 28), (24, 4), (24, 32)].map(|(pos, back)| owner(pos, back)), [Some(0), Some(24), None]);
    }
}
