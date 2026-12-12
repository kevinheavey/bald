//! Relocation tables decoded only when a consumer asks for them.
//!
//! DWARF relocations are most of a `-g` link's relocations and have one real consumer: the writer applying them.
//! Decoding them all while parsing cost gigabytes of arena and page faults
//! on the input phase's critical path, including for COMDAT copies that
//! are later discarded unread.
use anyhow::{Context, Result};
use bald_elf_abi::Rela;
use bald_elf_crel::{CompactDecode, CrelTable};
use bald_input_storage::LinkStorage;
use bald_par::Once;
use bald_reloc_records::{CompactRela, Relocations};
use std::num::NonZeroU32;
#[derive(Clone, Copy)]
enum LazyEncoding<'a> {
    Crel(CrelTable<'a>),
    Profile(&'a [u8], NonZeroU32),
    Wire { bytes: &'a [u8], count: usize, wire: bald_reloc_wire::Wire, machine: u16, target: &'a [u8] },
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<LazyRelocations>() <= 72);
/// A non-allocated section's CREL or profile REL table, size-checked at parse.
#[derive(Clone)]
pub struct LazyRelocations<'link> {
    target: u32,
    encoding: LazyEncoding<'link>,
    // An arena-owned view's address, without a lifetime: ObjectFile remains
    // covariant in 'link.
    decoded: Once<usize>,
}
impl<'link> LazyRelocations<'link> {
    /// The section whose bytes were captured when this table was registered.
    #[inline]
    pub fn target(&self) -> u32 {
        self.target
    }

    pub(crate) fn new(target: u32, table: CrelTable<'link>) -> Self {
        Self { target, encoding: LazyEncoding::Crel(table), decoded: Once::new() }
    }
    pub(crate) fn profile(target: u32, bytes: &'link [u8], symbols: NonZeroU32) -> Self {
        Self { target, encoding: LazyEncoding::Profile(bytes, symbols), decoded: Once::new() }
    }
    pub(crate) fn wire(
        id: u32,
        bytes: &'link [u8],
        count: usize,
        (wire, machine, target): (bald_reloc_wire::Wire, u16, &'link [u8]),
    ) -> Self {
        Self { target: id, encoding: LazyEncoding::Wire { bytes, count, wire, machine, target }, decoded: Once::new() }
    }
    pub fn count(&self) -> usize {
        match self.encoding {
            LazyEncoding::Crel(t) => t.count(),
            LazyEncoding::Profile(bytes, _) => bytes.len() / 16,
            LazyEncoding::Wire { count, .. } => count,
        }
    }
    pub fn decoded(&self, storage: &'link LinkStorage) -> Result<&'link Relocations<'link>> {
        if let Some(decoded) = self.kept() {
            return Ok(decoded);
        }
        let rows = match self.encoding {
            LazyEncoding::Wire { wire, machine, target, bytes, .. } => {
                let mut rows = Vec::new();
                bald_reloc_wire::decode_into(wire, machine, bytes, target, &mut rows)?;
                Relocations::Full(storage.retain(rows).as_slice())
            }
            LazyEncoding::Profile(bytes, symbols) => crate::decoded::profile(storage, bytes, symbols.get())?,
            LazyEncoding::Crel(table) => {
                crate::decoded::retained(storage, table).context("invalid CREL relocation table")?.0
            }
        };
        let decoded: &'link Relocations<'link> = storage.with_arena(|arena| &arena.copy_slice(&[rows])[0]);
        // Concurrent first users may produce equivalent copies.
        let address = std::ptr::from_ref(decoded) as usize;
        self.decoded.get_or_init(move || address);
        Ok(self.kept().unwrap_or(decoded))
    }
    fn kept(&self) -> Option<&'link Relocations<'link>> {
        // SAFETY: the address names an initialized arena-owned view whose
        // correctly typed rows and metadata both outlive all 'link borrows.
        self.decoded.get().map(|&address| unsafe { &*(address as *const Relocations<'link>) })
    }
    pub fn scratch(&self) -> Result<ScratchRelocations<'link>> {
        if let Some(decoded) = self.kept() {
            return Ok(ScratchRelocations::Kept(decoded));
        }
        let table = match self.encoding {
            LazyEncoding::Profile(bytes, symbols) => {
                let mut buffer = SCRATCH.with(|scratch| std::mem::take(&mut scratch.borrow_mut().full));
                buffer.clear();
                for bytes in bytes.as_chunks::<16>().0 {
                    match crate::decoded::profile_row(bytes, symbols.get()) {
                        Ok(row) => buffer.push(row),
                        Err(error) => {
                            give_full(buffer);
                            return Err(error);
                        }
                    }
                }
                return Ok(ScratchRelocations::Scratch(buffer));
            }
            LazyEncoding::Wire { wire, machine, target, bytes, .. } => {
                let mut buffer = SCRATCH.with(|scratch| std::mem::take(&mut scratch.borrow_mut().full));
                buffer.clear();
                return match bald_reloc_wire::decode_into(wire, machine, bytes, target, &mut buffer) {
                    Ok(()) => Ok(ScratchRelocations::Scratch(buffer)),
                    Err(error) => {
                        give_full(buffer);
                        Err(error)
                    }
                };
            }
            LazyEncoding::Crel(table) => table,
        };
        let mut buffer = SCRATCH.with(|scratch| std::mem::take(&mut scratch.borrow_mut().compact));
        match table.compact_vec(&mut buffer) {
            Ok(CompactDecode::Complete(())) => Ok(ScratchRelocations::Compact(buffer)),
            Ok(CompactDecode::NeedsFull) => {
                give_compact(buffer);
                Self::full_scratch(table)
            }
            Err(error) => {
                give_compact(buffer);
                Err(error).context("invalid CREL relocation table")
            }
        }
    }
    fn full_scratch(table: CrelTable<'_>) -> Result<ScratchRelocations<'link>> {
        let mut buffer = SCRATCH.with(|scratch| std::mem::take(&mut scratch.borrow_mut().full));
        match table.full_vec(&mut buffer) {
            Ok(()) => Ok(ScratchRelocations::Scratch(buffer)),
            Err(error) => {
                give_full(buffer);
                Err(error).context("invalid CREL relocation table")
            }
        }
    }
}
struct Buffers {
    full: Vec<Rela>,
    compact: Vec<CompactRela>,
}
thread_local! {
    static SCRATCH: std::cell::RefCell<Buffers> = const {
        std::cell::RefCell::new(Buffers { full: Vec::new(), compact: Vec::new() })
    };
}
fn give_full(buffer: Vec<Rela>) {
    SCRATCH.with(|scratch| {
        let mut scratch = scratch.borrow_mut();
        if scratch.full.capacity() < buffer.capacity() {
            scratch.full = buffer;
        }
    });
}
fn give_compact(buffer: Vec<CompactRela>) {
    SCRATCH.with(|scratch| {
        let mut scratch = scratch.borrow_mut();
        if scratch.compact.capacity() < buffer.capacity() {
            scratch.compact = buffer;
        }
    });
}
/// The borrowed view returned by `view` cannot outlive these owned scratch rows.
pub enum ScratchRelocations<'link> {
    Kept(&'link Relocations<'link>),
    Scratch(Vec<Rela>),
    Compact(Vec<CompactRela>),
}
impl ScratchRelocations<'_> {
    pub fn view(&self) -> Relocations<'_> {
        match self {
            Self::Kept(rows) => **rows,
            Self::Scratch(rows) => Relocations::Full(rows),
            Self::Compact(rows) => Relocations::Compact(rows),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.view().is_empty()
    }
    pub fn iter(&self) -> bald_reloc_records::iter::Iter<'_> {
        self.view().iter()
    }
}
impl Drop for ScratchRelocations<'_> {
    fn drop(&mut self) {
        match self {
            Self::Kept(_) => {}
            Self::Scratch(buffer) => give_full(std::mem::take(buffer)),
            Self::Compact(buffer) => give_compact(std::mem::take(buffer)),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::LazyRelocations;
    use bald_input_storage::LinkStorage;
    use bald_reloc_records::Relocations;
    const TABLE: &[u8] = &[30, 7, 2, 4, 0x7c, 9, 0x7f, 0x8e, 1, 0x7d, 8];
    fn fields(relas: Relocations<'_>) -> Vec<(u64, u32, u32, i64)> {
        relas.iter().map(|r| (r.r_offset, r.sym(), r.rtype(), r.r_addend)).collect()
    }
    #[test]
    fn profile_lazy_rows_decode_their_records() {
        let mut bytes = [0u8; 16];
        bytes[12] = 1;
        let table = LazyRelocations::profile(3, &bytes, std::num::NonZeroU32::new(2).unwrap());
        assert_eq!(table.count(), 1);
        assert_eq!(table.scratch().unwrap().iter().next().unwrap().sym(), 1);
        let storage = bald_input_storage::LinkStorage::new();
        assert_eq!(table.decoded(&storage).unwrap().iter().next().unwrap().sym(), 1);
    }
    #[test]
    fn implicit_addend_stays_with_its_target() {
        let storage = LinkStorage::new();
        // R_386_32 at offset zero, symbol one.
        let bytes = [0, 0, 0, 0, 1, 1, 0, 0];
        let target = (-19i32).to_le_bytes();
        let wire = bald_reloc_wire::Wire::Rel32 { big: false };
        let lazy = LazyRelocations::wire(7, &bytes, 1, (wire, bald_elf_types::EM_386, &target));
        assert_eq!(lazy.target(), 7);
        assert_eq!(fields(lazy.scratch().unwrap().view()), [(0, 1, 1, -19)]);
        assert_eq!(fields(*lazy.decoded(&storage).unwrap()), [(0, 1, 1, -19)]);
        assert_eq!(lazy.target(), 7);
    }

    #[test]
    fn scratch_and_retained_decodes_agree() {
        let storage = LinkStorage::new();
        let lazy = LazyRelocations::new(3, super::CrelTable::parse(TABLE).unwrap());
        let expected = [(0, 2, 4, -4), (4, 1, 4, -4), (72, 1, 1, 4)];
        // Scratch decoding leaves nothing retained, and repeats identically.
        assert_eq!(fields(lazy.scratch().unwrap().view()), expected);
        assert_eq!(fields(lazy.scratch().unwrap().view()), expected);
        let kept = lazy.decoded(&storage).unwrap();
        assert_eq!(fields(*kept), expected);
        assert!(std::ptr::eq(lazy.decoded(&storage).unwrap(), kept));
        assert!(matches!(
            lazy.scratch().unwrap(),
            super::ScratchRelocations::Kept(relas) if std::ptr::eq(relas, kept)
        ));
    }
    #[test]
    fn malformed_tables_fail_on_use() {
        let storage = LinkStorage::new();
        let lazy = LazyRelocations::new(3, super::CrelTable::parse(&[12, 7, 0x80]).unwrap());
        assert!(lazy.scratch().is_err());
        assert!(lazy.decoded(&storage).is_err());
    }
}
