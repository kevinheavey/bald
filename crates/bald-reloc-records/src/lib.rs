//! Checked compact decoded records; full ELF RELA remains the semantic view.
pub mod bounds;
pub mod iter;

use bald_elf_abi::Rela;

/// Borrow whole ELF64 RELA rows, including tables at unaligned file offsets.
/// Callers interpret each field in the table's byte order.
#[inline]
pub fn rela_records(bytes: &[u8]) -> Option<&[Rela]> {
    bytemuck::try_cast_slice(bytes).ok()
}

/// Exact for representable fields. Other valid records use full RELA storage.
/// A short relocation keeps both halves of ELF r_info in place. The
/// spare bits above the relocation kind carry the offset. Those above
/// the symbol carry a signed addend. Larger records use the full table.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct CompactRela(u64);

impl CompactRela {
    // From high to low, signed addend (16), symbol (16), offset (22), type (10).
    const INFO: u64 = 0x0000_ffff_0000_03ff;

    #[inline(always)]
    pub fn encode(record: Rela) -> Option<Self> {
        let large_info = record.r_info & !Self::INFO;
        let large_offset = record.r_offset >> 22;
        // Bias the i16 range to 0..65536. The unsigned check rejects
        // both ends of the i64 range, including values that wrap here.
        let large_addend = (record.r_addend.wrapping_add(1 << 15) as u64) >> 16;
        if large_info | large_offset | large_addend != 0 {
            return None;
        }
        Some(Self(record.r_info | record.r_offset << 10 | (record.r_addend as u64) << 48))
    }

    #[inline(always)]
    pub fn decode(self) -> Rela {
        Rela {
            r_offset: u64::from((self.0 as u32) >> 10),
            r_info: self.0 & Self::INFO,
            r_addend: (self.0 as i64) >> 48,
        }
    }
}

/// Borrowed native records or compact decoded CREL. Iteration yields full values.
#[derive(Clone, Copy)]
pub enum Relocations<'a> {
    Full(&'a [Rela]),
    Compact(&'a [CompactRela]),
}

impl<'a> Relocations<'a> {
    /// The views use the same representation and point to the same rows,
    /// including the length. Used to validate caches after section edits.
    #[inline]
    pub fn same_storage(self, other: Relocations<'_>) -> bool {
        match (self, other) {
            (Relocations::Full(a), Relocations::Full(b)) => std::ptr::eq(a, b),
            (Relocations::Compact(a), Relocations::Compact(b)) => std::ptr::eq(a, b),
            _ => false,
        }
    }

    #[inline]
    pub fn len(self) -> usize {
        match self {
            Self::Full(rows) => rows.len(),
            Self::Compact(rows) => rows.len(),
        }
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn is_compact(self) -> bool {
        matches!(self, Self::Compact(_))
    }

    #[inline]
    pub fn get(self, index: usize) -> Option<Rela> {
        match self {
            Self::Full(rows) => rows.get(index).copied(),
            Self::Compact(rows) => rows.get(index).map(|row| row.decode()),
        }
    }

    #[inline]
    pub fn at(self, index: usize) -> Rela {
        self.get(index).expect("relocation index out of bounds")
    }

    /// Preserve the borrowed representation for ordered input. Only shuffled
    /// tables need allocation; stable sorting keeps same-offset RELAX pairs.
    #[inline]
    pub fn in_offset_order<'s>(self, scratch: &'s mut Vec<Rela>) -> Relocations<'s>
    where
        'a: 's,
    {
        let ordered = match self {
            Self::Full(rows) => rows.is_sorted_by_key(|row| row.r_offset),
            Self::Compact(rows) => rows.is_sorted_by_key(|row| row.decode().r_offset),
        };
        if ordered {
            return self;
        }
        self.sorted(scratch)
    }

    #[cold]
    #[inline(never)]
    fn sorted<'s>(self, scratch: &'s mut Vec<Rela>) -> Relocations<'s>
    where
        'a: 's,
    {
        scratch.extend(self);
        scratch.sort_by_key(|record| record.r_offset);
        Relocations::Full(scratch)
    }

    /// Borrow native RELA directly; decode compact records into `scratch`.
    /// The returned reference cannot outlive either the input or scratch borrow.
    /// ```compile_fail,E0499
    /// use bald_elf_abi::Rela;
    /// use bald_reloc_records::Relocations;
    /// use std::mem::MaybeUninit;
    /// let rows = [Rela { r_offset: 1, r_info: 0, r_addend: 0 }];
    /// let records = Relocations::Full(&rows);
    /// let mut scratch = MaybeUninit::uninit();
    /// let first = records.at_with_scratch(0, &mut scratch);
    /// let second = records.at_with_scratch(0, &mut scratch);
    /// std::hint::black_box((first, second));
    /// ```
    #[inline(always)]
    pub fn at_with_scratch<'scratch>(
        self,
        index: usize,
        scratch: &'scratch mut std::mem::MaybeUninit<Rela>,
    ) -> &'scratch Rela
    where
        'a: 'scratch,
    {
        match self {
            Self::Full(rows) => rows.get(index).expect("relocation index out of bounds"),
            Self::Compact(rows) => scratch.write(rows.get(index).expect("relocation index out of bounds").decode()),
        }
    }

    #[inline]
    pub fn get_range<R>(self, range: R) -> Option<Self>
    where
        R: std::slice::SliceIndex<[Rela], Output = [Rela]>
            + std::slice::SliceIndex<[CompactRela], Output = [CompactRela]>,
    {
        match self {
            Self::Full(rows) => rows.get(range).map(Self::Full),
            Self::Compact(rows) => rows.get(range).map(Self::Compact),
        }
    }

    #[inline]
    pub fn slice<R>(self, range: R) -> Self
    where
        R: std::slice::SliceIndex<[Rela], Output = [Rela]>
            + std::slice::SliceIndex<[CompactRela], Output = [CompactRela]>,
    {
        self.get_range(range).expect("relocation range out of bounds")
    }

    #[inline]
    pub fn iter(self) -> iter::Iter<'a> {
        match self {
            Self::Full(rows) => iter::Iter::Full(rows.iter()),
            Self::Compact(rows) => iter::Iter::Compact(rows.iter()),
        }
    }

    #[inline]
    pub fn partition_point(self, mut predicate: impl FnMut(&Rela) -> bool) -> usize {
        match self {
            Self::Full(rows) => rows.partition_point(predicate),
            Self::Compact(rows) => rows.partition_point(|row| predicate(&row.decode())),
        }
    }

    pub fn to_vec(self) -> Vec<Rela> {
        match self {
            Self::Full(rows) => rows.to_vec(),
            Self::Compact(rows) => rows.iter().map(|row| row.decode()).collect(),
        }
    }

    pub fn is_sorted_by_key<K: Ord>(self, mut key: impl FnMut(&Rela) -> K) -> bool {
        self.iter().is_sorted_by_key(|row| key(&row))
    }

    pub fn storage_bytes(self) -> usize {
        match self {
            Self::Compact(rows) => size_of_val(rows),
            Self::Full(rows) => size_of_val(rows),
        }
    }
}

impl<'a> IntoIterator for Relocations<'a> {
    type Item = Rela;
    type IntoIter = iter::Iter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &Relocations<'a> {
    type Item = Rela;
    type IntoIter = iter::Iter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests;

impl Default for Relocations<'_> {
    fn default() -> Self {
        Self::Full(&[])
    }
}
