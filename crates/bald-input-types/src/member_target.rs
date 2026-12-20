//! Native target facts collected while opening lazy inputs.
use bald_elf_types::{EI_DATA, EI_TRANSCODED_MSB, EI_WIDENED_ELF32, ELF_MAGIC, ELFCLASS32, ELFDATA2MSB, ET_REL};
use bald_par::Once;
use std::sync::atomic::{AtomicBool, Ordering};

/// e_machine, ELFCLASS32 and big endian. ELF flags concern selected objects
/// only. In particular, both big-endian PPC64 ABIs have the same identity.
pub type Ident = (u16, bool, bool);

/// Skip archive metadata, shared objects and other non-relocatable members.
/// Read just the front of the header, even when the member has no symbols.
#[inline]
pub fn native(data: &[u8]) -> Option<Ident> {
    let h = data.get(..20)?;
    let big = h[EI_DATA] == ELFDATA2MSB;
    let half = |n: usize| {
        let bytes = [h[n], h[n + 1]];
        if big { u16::from_be_bytes(bytes) } else { u16::from_le_bytes(bytes) }
    };
    if !h.starts_with(&ELF_MAGIC) || half(16) != ET_REL {
        return None;
    }
    // A standalone --start-lib object may have been transcoded during the
    // read. Decode the stored header above and compare its original target.
    let elf32 = h[4] == ELFCLASS32 || h[EI_WIDENED_ELF32] == ELFCLASS32;
    Some((half(18), elf32, big || h[EI_TRANSCODED_MSB] == ELFDATA2MSB))
}

/// Most links use a single native target. Remember agreement, never an input
/// name or order. Observations from speculative opens can only force another
/// check. Only the ordered list of committed inputs can decide a mismatch.
#[derive(Default)]
pub struct NativeTargets {
    first: Once<Ident>,
    mixed: AtomicBool,
}

impl NativeTargets {
    /// Called by LLD's archive and --start-lib readers with the header hot.
    /// No writes after the first native input on a homogeneous link.
    #[inline]
    pub fn observe(&self, data: &[u8]) {
        if let Some(ident) = native(data)
            && *self.first.get_or_init(|| ident) != ident
        {
            self.mixed.store(true, Ordering::Relaxed);
        }
    }

    /// Input expansion has joined all workers before this is read.
    pub fn uniform(&self) -> Option<Ident> {
        self.first.get().copied().filter(|_| !self.mixed.load(Ordering::Relaxed))
    }
}
