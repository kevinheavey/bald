use bald_elf_abi::Rela;

/// Initialized entries of a retained ELF relocation table.
pub struct Relocations(Storage);

enum Storage {
    Heap(Vec<Rela>),
    Pages(memmap2::MmapMut),
}

impl Relocations {
    /// Let the writers fault in their own zeroed pages. A mapping can
    /// fail under a process limit. Callers can still use the heap.
    pub fn try_mapped(count: usize) -> Option<Self> {
        let bytes = std::alloc::Layout::array::<Rela>(count).ok()?.size();
        let map = memmap2::MmapMut::map_anon(bytes).ok()?;
        bytemuck::try_cast_slice::<u8, Rela>(&map).ok()?;
        Some(Self(Storage::Pages(map)))
    }

    pub fn as_mut_slice(&mut self) -> &mut [Rela] {
        match &mut self.0 {
            Storage::Heap(v) => v,
            Storage::Pages(m) => bytemuck::cast_slice_mut(m),
        }
    }
}

impl std::ops::Deref for Relocations {
    type Target = [Rela];

    fn deref(&self) -> &[Rela] {
        match &self.0 {
            Storage::Heap(v) => v,
            Storage::Pages(m) => bytemuck::cast_slice(m),
        }
    }
}

impl<'a> IntoIterator for &'a Relocations {
    type Item = &'a Rela;
    type IntoIter = std::slice::Iter<'a, Rela>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut Relocations {
    type Item = &'a mut Rela;
    type IntoIter = std::slice::IterMut<'a, Rela>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl From<Vec<Rela>> for Relocations {
    fn from(entries: Vec<Rela>) -> Self {
        Self(Storage::Heap(entries))
    }
}

impl FromIterator<Rela> for Relocations {
    fn from_iter<I: IntoIterator<Item = Rela>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Vec<_>>())
    }
}

#[test]
fn initialized_tables_keep_their_full_extent() {
    assert!(Relocations::try_mapped(usize::MAX).is_none());
    let count = 100_000;
    let mut table = Relocations::try_mapped(count).unwrap();
    assert_eq!(table.len(), count);
    assert!(table.iter().all(|r| r.r_offset == 0 && r.r_info == 0 && r.r_addend == 0));
    table.as_mut_slice()[count - 1].r_addend = -17;
    let addend = table[count - 1].r_addend;
    assert_eq!(addend, -17);
}
