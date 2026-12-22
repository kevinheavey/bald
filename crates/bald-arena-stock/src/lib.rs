//! A stock of populated arena blocks, built by helper threads on otherwise
//! idle hardware threads while the link opens its inputs.
//!
//! On a host without free huge pages every arena block faults in 4 KiB pages,
//! and concurrent anonymous faults cost about 3 us each (zone lock, entry and
//! return). A pool that leaves SMT siblings idle can take those faults off the
//! workers. Helpers touch each page rather than use MADV_POPULATE_WRITE: page
//! faults take only the per-VMA lock, while populate holds mmap_lock for the
//! whole block and stalls every input mmap.

#[cfg(unix)]
use bald_memory_advice::reservation::{ARENA_ALIGNMENT, Reservation};
use bald_par::{Mutex, OnceFlag};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// Every stocked block has this size; arena blocks grow to the same size.
pub const SIZE: usize = 32 << 20;

/// Only Unix stocks blocks.
#[cfg(not(unix))]
pub enum Reservation {}

static READY: Mutex<Vec<Reservation>> = Mutex::new(Vec::new());
static ACTIVE: AtomicBool = AtomicBool::new(false);
static START: OnceFlag = OnceFlag::new();

#[cfg(not(unix))]
fn populated_block() -> Option<Reservation> {
    None
}

#[cfg(unix)]
fn populated_block() -> Option<Reservation> {
    let region = Reservation::anonymous(SIZE + ARENA_ALIGNMENT)?.trim_for_arena()?;
    region.pages().advise_arena();
    let addr = region.address();
    // SAFETY: the mapping is fresh and no worker can access it yet.
    unsafe {
        for offset in (0..SIZE).step_by(4096) {
            std::ptr::write_volatile(addr.add(offset), 0);
        }
    }
    Some(region)
}

/// Start `threads` helpers that together populate up to `blocks` blocks.
/// Only the first call in a process has an effect; stocked blocks that no
/// link takes stay mapped until the process exits.
pub fn stock(threads: usize, blocks: usize) {
    if threads == 0 || blocks == 0 {
        return;
    }
    START.call_once(|| {
        ACTIVE.store(true, Ordering::Release);
        let remaining = Arc::new(AtomicUsize::new(blocks));
        for index in 0..threads {
            let remaining = remaining.clone();
            let _ = std::thread::Builder::new().name("bald-arena-stock".into()).spawn(move || {
                // Inside a build, helpers past the first run on spare job slots.
                let mut slot = bald_execution::HelperSlot::new(index);
                while remaining.load(Ordering::Relaxed) > 0 {
                    if !slot.acquire() {
                        continue;
                    }
                    if remaining.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_sub(1)).is_err() {
                        break;
                    }
                    let Some(block) = populated_block() else { return };
                    READY.with(|ready| ready.push(block));
                }
            });
        }
    });
}

/// Take a stocked block, if one is ready.
#[inline]
pub fn take() -> Option<Reservation> {
    if !ACTIVE.load(Ordering::Acquire) {
        return None;
    }
    READY.with(|ready| ready.pop())
}
