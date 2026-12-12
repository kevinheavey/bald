use super::AlignmentPower;
use anyhow::Result;
use std::{collections::BTreeMap, marker::PhantomData};
type Allocations = BTreeMap<(usize, usize), (u64, u64)>;
#[derive(Default)]
pub(super) struct Collecting;
pub(super) struct Placed;
/// Reuse each alignment slot for its address. The intermediate map never escapes placement.
#[derive(Default)]
pub(super) struct CommonTable<Phase>(Allocations, PhantomData<Phase>);
pub(super) struct Allocation<'a>(&'a mut (u64, u64));
impl Allocation<'_> {
    pub(super) fn include(&mut self, power: AlignmentPower, size: u64) {
        let (alignment, extent) = &mut *self.0;
        *alignment = (*alignment).max(u64::from(power.0));
        *extent = (*extent).max(size);
    }
}
impl CommonTable<Collecting> {
    pub(super) fn insert(&mut self, key: (usize, usize), power: AlignmentPower, size: u64) {
        self.0.insert(key, (u64::from(power.0), size));
    }
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }
    pub(super) fn allocations(&mut self) -> impl Iterator<Item = ((usize, usize), Allocation<'_>)> {
        self.0.iter_mut().map(|(&r, v)| (r, Allocation(v)))
    }
    pub(super) fn place(mut self, end: &mut u64) -> Result<CommonTable<Placed>> {
        place_allocations(self.0.values_mut(), end).map_err(anyhow::Error::msg)?;
        Ok(CommonTable(self.0, PhantomData))
    }
}
#[inline(always)]
fn place_allocations<'a>(
    allocations: impl Iterator<Item = &'a mut (u64, u64)>,
    end: &mut u64,
) -> Result<(), &'static str> {
    for (slot, size) in allocations {
        if *size > u64::from(u32::MAX) {
            return Err("common data exceeds section size limit");
        }
        *slot = bald_wasm_select::select::checked_align(*end, *slot as u32)?;
        *end = slot.checked_add(*size).ok_or("common allocation overflow")?;
    }
    Ok(())
}
impl CommonTable<Placed> {
    pub(super) fn into_addresses(self) -> Allocations {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::{AlignmentPower, Collecting, CommonTable};
    #[test]
    fn placement_uses_largest_size_and_alignment_independently() {
        let mut table = CommonTable::<Collecting>::default();
        table.insert((0, 0), AlignmentPower(1), 9);
        table.insert((0, 1), AlignmentPower(2), 2);
        table.allocations().next().unwrap().1.include(AlignmentPower(4), 3);
        let mut end = 1;
        let placed = table.place(&mut end).unwrap().into_addresses();
        assert_eq!(placed[&(0, 0)], (16, 9));
        assert_eq!(placed[&(0, 1)], (28, 2));
        assert_eq!(end, 30);
    }
}

#[cfg(kani)]
mod proofs;
