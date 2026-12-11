//! Only slots from the full link survive another object's replacement.
use bald_elf_replace_image::{Image, Import};
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Areas, Old, Plan, Slot};
use rayon::slice::ParallelSliceMut as _;
use rustc_hash::{FxHashMap, FxHashSet};
#[repr(transparent)]
#[derive(Clone, Copy)]
pub(super) struct UnverifiedSlot(pub(super) u64);
#[repr(transparent)]
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct LinkedSlot(u64);
#[repr(transparent)]
#[derive(Clone, Copy)]
pub(super) struct PatchSlot(u64);

impl LinkedSlot {
    pub(super) fn address(self) -> u64 {
        self.0
    }
}
impl PatchSlot {
    pub(super) fn address(self) -> u64 {
        self.0
    }
}

pub(super) fn linked(image: &Image<'_>, areas: &Areas) -> impl Fn(u64) -> bool + use<> {
    let tables = [b".got".as_slice(), b".got.plt"].map(|name| image.elf.find(name).map(|i| image.elf.sections[i]));
    let (room, end) = (areas.room, areas.relro.end());
    move |at| linked_slot(UnverifiedSlot(at), &tables, room, end).is_some()
}

// A previous patch's slot can belong to an object outside this edit.
fn linked_slot(
    UnverifiedSlot(at): UnverifiedSlot,
    tables: &[Option<bald_elf_replace_elf::Section>; 2],
    room: u64,
    end: u64,
) -> Option<LinkedSlot> {
    ((room == 0 || at < room || at >= end)
        && tables.iter().flatten().any(|table| table.addr <= at && at - table.addr < table.size))
    .then_some(LinkedSlot(at))
}

type Imports = FxHashMap<Vec<u8>, Import>;

/// Validate both maps in place. Only this module can turn their surviving addresses into linked slots.
pub(super) struct LinkedImports {
    imports: Imports,
    preemptible: Imports,
}

#[derive(Clone, Copy)]
pub(super) struct LinkedImport<'a>(&'a Import);

impl LinkedImport<'_> {
    pub(super) fn index(self) -> u32 {
        self.0.index
    }
    pub(super) fn address(self) -> u64 {
        self.0.address
    }
    pub(super) fn plt(self) -> Option<u64> {
        self.0.plt
    }
    pub(super) fn call_slot(self) -> Option<LinkedSlot> {
        self.0.plt_got.or(self.0.got).map(LinkedSlot)
    }
    pub(super) fn address_slot(self) -> Option<LinkedSlot> {
        self.0.got.or(self.0.plt_got).map(LinkedSlot)
    }
    pub(super) fn thread_slot(self) -> Option<LinkedSlot> {
        self.0.thread_got.map(LinkedSlot)
    }
}

pub(super) trait ImportNames {
    fn get(&self, name: &[u8]) -> Option<LinkedImport<'_>>;
    fn preemptible(&self, name: &[u8]) -> Option<LinkedImport<'_>>;
}
impl ImportNames for LinkedImports {
    fn get(&self, name: &[u8]) -> Option<LinkedImport<'_>> {
        self.imports.get(name).map(LinkedImport)
    }

    fn preemptible(&self, name: &[u8]) -> Option<LinkedImport<'_>> {
        self.preemptible.get(name).map(LinkedImport)
    }
}
impl LinkedImports {
    pub(super) fn take<F: Fn(u64) -> bool>(
        plan: &mut Plan,
        objects: &[(&Object<'_>, &Old)],
        linked: F,
    ) -> (Self, impl Fn(UnverifiedSlot) -> Option<LinkedSlot> + use<F>) {
        let gone = bald_elf_replace_plan::replaced::<false>(objects);
        let validate = move |UnverifiedSlot(at)| (!gone.contains(at) && linked(at)).then_some(LinkedSlot(at));
        let mut imports = std::mem::take(&mut plan.imports);
        let mut preemptible = std::mem::take(&mut plan.preemptible);
        for import in imports.values_mut().chain(preemptible.values_mut()) {
            for slot in [&mut import.got, &mut import.plt_got, &mut import.thread_got] {
                *slot = slot.map(UnverifiedSlot).and_then(&validate).map(LinkedSlot::address);
            }
        }
        (Self { imports, preemptible }, validate)
    }
    pub(super) fn plt_slots(&self) -> impl Iterator<Item = LinkedSlot> {
        self.imports.values().chain(self.preemptible.values()).filter_map(|import| import.plt_got.map(LinkedSlot))
    }
    pub(super) fn restore_preemptible(self, plan: &mut Plan) {
        plan.preemptible = self.preemptible;
    }
}

/// Index the full link's address slots below the space reserved for patches.
pub(super) fn slots_held(image: &Image<'_>, room: u64) -> Vec<(u64, LinkedSlot)> {
    let Some(table) = image.elf.find(b".got").map(|i| image.elf.sections[i]) else {
        return Vec::new();
    };
    let end = if room == 0 { table.addr + table.size } else { room.min(table.addr + table.size) };
    let within = |at: u64| table.addr <= at && at < end;
    let relocated = image.dynamic_relocations().iter().filter(|rela| within(rela.offset));
    if image.elf.header.kind == bald_elf_types::ET_DYN {
        let relative = image.machine.unwrap_or(bald_elf_replace_arch::Machine::X86_64).kinds().relative;
        // Those a link packs are in a table of their own, with each value in its slot.
        let packed = bald_elf_replace_relr::relatives(image, relative);
        let addressed = relocated.chain(packed.iter().filter(|rela| within(rela.offset)));
        let addressed = addressed.filter(|rela| rela.kind == relative && rela.sym == 0);
        let mut held: Vec<(u64, LinkedSlot)> =
            addressed.map(|rela| (rela.addend as u64, LinkedSlot(rela.offset))).collect();
        held.par_sort_unstable();
        return held;
    }
    // Where nothing is relocated at load, a slot holds its address already.
    let filled: FxHashSet<u64> = relocated.map(|rela| rela.offset).collect();
    let bytes = table.bytes(image.elf.data).unwrap_or_default();
    let slot = |(i, word): (usize, &[u8; 8])| (u64::from_le_bytes(*word), table.addr + 8 * i as u64);
    let held = bytes.as_chunks::<8>().0.iter().enumerate().map(slot);
    let mut held: Vec<(u64, LinkedSlot)> = held
        .filter(|&(address, at)| address != 0 && within(at) && !filled.contains(&at))
        .map(|(address, at)| (address, LinkedSlot(at)))
        .collect();
    held.par_sort_unstable();
    held
}

pub(super) fn slot_for(
    slots: &mut FxHashMap<Vec<u8>, PatchSlot>,
    key: &[u8],
    areas: &mut Areas,
    plan: &mut Plan,
    value: Slot,
) -> Result<PatchSlot, String> {
    if let Some(&slot) = slots.get(key) {
        return Ok(slot);
    }
    // Prefer space protected after relocation.
    let area = if areas.relro.end() != 0 { &mut areas.relro } else { &mut areas.data };
    let at = area.take(8, 8)?;
    plan.slots.push((at, value));
    let at = PatchSlot(at);
    slots.insert(key.to_vec(), at);
    Ok(at)
}

#[cfg(test)]
mod tests {
    use super::{LinkedSlot, PatchSlot, UnverifiedSlot, linked_slot};
    use bald_elf_replace_elf::Section;

    #[test]
    fn only_the_original_parts_of_both_tables_are_reusable() {
        let tables = [0x1000, 0x3000].map(|addr| Some(Section { addr, size: 0x100, ..Section::default() }));
        let check = |at| linked_slot(UnverifiedSlot(at), &tables, 0x1080, 0x3010).map(LinkedSlot::address);
        assert_eq!(check(0x0ff8), None);
        assert_eq!(check(0x1000), Some(0x1000));
        assert_eq!(check(0x1078), Some(0x1078));
        assert_eq!(check(0x1080), None);
        assert_eq!(check(0x3000), None);
        assert_eq!(check(0x3010), Some(0x3010));
        assert_eq!(check(0x3100), None);
        assert!(linked_slot(UnverifiedSlot(0x1080), &tables, 0, 0).is_some());
    }

    const _: () = assert!(size_of::<PatchSlot>() == size_of::<u64>());
    const _: () = assert!(size_of::<Option<UnverifiedSlot>>() == size_of::<Option<u64>>());
    const _: () = assert!(size_of::<(u64, LinkedSlot)>() == size_of::<(u64, u64)>());
}
