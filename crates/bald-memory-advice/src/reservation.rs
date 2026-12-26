//! Ownership of private anonymous Unix mappings, including ranges whose
//! contents are later replaced in place. Only the address range is owned.
//! A reservation by itself makes no promise about permissions or contents.
use std::sync::atomic::{AtomicPtr, Ordering};

/// Arena blocks align to this boundary for transparent huge pages.
pub const ARENA_ALIGNMENT: usize = super::HUGE;

/// A uniquely owned mapped range. Storing the address in an AtomicPtr
/// preserves provenance when the owner moves between threads.
pub struct Reservation {
    address: AtomicPtr<u8>,
    size: usize,
}

impl Reservation {
    #[inline]
    pub fn anonymous(size: usize) -> Option<Self> {
        Self::map(size, libc::PROT_READ | libc::PROT_WRITE, 0)
    }

    /// A writable reservation without up-front swap commitment where supported.
    #[inline]
    pub fn anonymous_noreserve(size: usize) -> Option<Self> {
        // FreeBSD removed MAP_NORESERVE and DragonFly ignores it.
        let flags = cfg_select! {
            any(target_os = "linux", target_os = "android", target_vendor = "apple",
                target_os = "openbsd", target_os = "netbsd", target_os = "solaris",
                target_os = "illumos", target_os = "haiku", target_os = "emscripten",
                target_os = "cygwin", target_os = "l4re") => { libc::MAP_NORESERVE }
            _ => { 0 }
        };
        Self::map(size, libc::PROT_READ | libc::PROT_WRITE, flags)
    }

    #[cfg(target_os = "linux")]
    #[inline]
    pub fn inaccessible(size: usize) -> Option<Self> {
        Self::map(size, libc::PROT_NONE, libc::MAP_NORESERVE)
    }

    #[inline]
    fn map(size: usize, protection: libc::c_int, flags: libc::c_int) -> Option<Self> {
        // SAFETY: no constructor requests fixed placement.
        // A successful call gives us a fresh range of the requested size.
        let address = unsafe {
            libc::mmap(std::ptr::null_mut(), size, protection, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | flags, -1, 0)
        };
        (address != libc::MAP_FAILED).then(|| Self { address: AtomicPtr::new(address.cast()), size })
    }

    #[inline]
    pub fn address(&self) -> *mut u8 {
        self.address.load(Ordering::Relaxed)
    }

    #[inline]
    pub fn size(&self) -> usize {
        self.size
    }

    /// Give up automatic unmapping, for callers that retain the address.
    #[inline]
    pub fn into_raw(mut self) -> *mut u8 {
        let address = *self.address.get_mut();
        std::mem::forget(self);
        address
    }

    /// Own only the first `size` bytes from now on. For a failed `mremap` or `mmap` at a fixed place in the rest: Linux
    /// can have unmapped that before it failed, and another thread can have the addresses since. They are not this
    /// owner's to unmap; what is still mapped there stays so.
    #[inline]
    pub fn disown_from(&mut self, size: usize) {
        self.size = self.size.min(size);
    }

    /// Trim one huge page of slack, leaving a huge-page-aligned arena.
    /// Consuming the owner prevents accidental double unmapping on error.
    #[inline]
    pub fn trim_for_arena(mut self) -> Option<Self> {
        let size = self.size.checked_sub(ARENA_ALIGNMENT)?;
        if size == 0 || !size.is_multiple_of(ARENA_ALIGNMENT) {
            return None;
        }
        let raw = *self.address.get_mut();
        // The checked end covers the next aligned address. The prefix
        // consumes less than a full page of slack, so a tail always remains.
        raw.addr().checked_add(self.size)?;
        let prefix = raw.addr().next_multiple_of(ARENA_ALIGNMENT) - raw.addr();
        let tail = ARENA_ALIGNMENT - prefix;
        let start = raw.wrapping_add(prefix);
        // All fallible calculations precede the split. The retained region
        // and both discarded pieces are disjoint.
        *self.address.get_mut() = start;
        self.size = size;
        if prefix > 0 {
            drop(Self { address: AtomicPtr::new(raw), size: prefix });
        }
        drop(Self { address: AtomicPtr::new(start.wrapping_add(size)), size: tail });
        Some(self)
    }
}

impl Drop for Reservation {
    #[inline]
    fn drop(&mut self) {
        if self.size == 0 {
            return;
        }
        // SAFETY: the range still belongs solely to this owner.
        unsafe { libc::munmap((*self.address.get_mut()).cast(), self.size) };
    }
}
