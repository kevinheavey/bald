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
use bald_reloc_records::{CompactRela, Relocations};
use std::num::NonZeroU32;
use std::sync::atomic::{AtomicPtr, Ordering};
#[derive(Clone, Copy)]
pub enum LazyEncoding<'a> {
    Crel(CrelTable<'a>),
    Profile(&'a [u8], NonZeroU32),
    Wire { bytes: &'a [u8], count: usize, wire: bald_reloc_wire::Wire, machine: u16, target: &'a [u8] },
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<LazyRelocations>() <= 72);
/// A non-allocated section's CREL or profile REL table, size-checked at parse.
pub struct LazyRelocations<'link> {
    target: u32,
    encoding: LazyEncoding<'link>,
    /// Holds the decoded rows. The table keeps it, rather than taking one from
    /// each caller, because `decoded` names rows in it at any later 'link.
    storage: &'link LinkStorage,
    /// A `Relocations` in `storage`, or null, without a lifetime: ObjectFile
    /// remains covariant in 'link.
    decoded: AtomicPtr<()>,
}
impl Clone for LazyRelocations<'_> {
    fn clone(&self) -> Self {
        Self {
            target: self.target,
            encoding: self.encoding,
            storage: self.storage,
            decoded: AtomicPtr::new(self.decoded.load(Ordering::Acquire)),
        }
    }
}
impl<'link> LazyRelocations<'link> {
    /// The section whose bytes were captured when this table was registered.
    #[inline]
    pub fn target(&self) -> u32 {
        self.target
    }

    pub fn new(storage: &'link LinkStorage, target: u32, encoding: LazyEncoding<'link>) -> Self {
        Self { target, encoding, storage, decoded: AtomicPtr::default() }
    }
    pub fn count(&self) -> usize {
        match self.encoding {
            LazyEncoding::Crel(t) => t.count(),
            LazyEncoding::Profile(bytes, _) => bytes.len() / 16,
            LazyEncoding::Wire { count, .. } => count,
        }
    }
    pub fn decoded(&self) -> Result<&'link Relocations<'link>> {
        if let Some(decoded) = self.kept() {
            return Ok(decoded);
        }
        let storage = self.storage;
        let rows = match self.encoding {
            LazyEncoding::Wire { wire, machine, target, bytes, .. } => {
                let mut rows = Vec::new();
                bald_reloc_wire::decode_into(wire, machine, bytes, target, &mut rows)?;
                Relocations::Full(storage.retain(rows).as_slice())
            }
            LazyEncoding::Profile(bytes, symbols) => crate::decoded::profile(storage, bytes, symbols)?,
            LazyEncoding::Crel(table) => {
                crate::decoded::retained(storage, table).context("invalid CREL relocation table")?.0
            }
        };
        let decoded: &'link Relocations<'link> = storage.with_arena(|arena| &arena.copy_slice(&[rows])[0]);
        // Concurrent first users may produce equivalent copies.
        let address = std::ptr::from_ref(decoded).cast_mut().cast();
        let _ = self.decoded.compare_exchange(std::ptr::null_mut(), address, Ordering::AcqRel, Ordering::Acquire);
        Ok(self.kept().unwrap_or(decoded))
    }
    fn kept(&self) -> Option<&'link Relocations<'link>> {
        // SAFETY: a non-null address names an initialized view in `storage`,
        // which is borrowed for the 'link this table was made with, and so for
        // any it is viewed at. The rows borrow only that and the input.
        unsafe { self.decoded.load(Ordering::Acquire).cast::<Relocations<'link>>().as_ref() }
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
