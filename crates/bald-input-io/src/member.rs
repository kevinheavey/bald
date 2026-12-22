//! Read-ahead for a group of mapped thin archive members.
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

const MAX_BYTES: usize = 1 << 20;
const HEADER_WINDOW: u64 = 128 << 10;
const TRAILER_WINDOW: u64 = 64 << 10;

// On Linux x86-64 advice is rounded out to 4 KiB pages. Avoid requesting
// the last 16 pages twice if they overlap the start of the member.
fn trailer_start(len: u64) -> Option<u64> {
    (len > HEADER_WINDOW).then(|| (len.next_multiple_of(4096) - TRAILER_WINDOW).max(HEADER_WINDOW))
}

/// One probe budget per link.
#[derive(Default)]
pub struct ReadAhead {
    remaining: AtomicUsize,
    cold: AtomicBool,
}

impl ReadAhead {
    /// Enable one sampling window at the start of ELF input expansion.
    pub fn enable(&self) {
        self.remaining.store(16, Relaxed);
    }

    /// For a regular member whose opened size matches the archive header,
    /// advise only if it will be mapped and is small enough to read ahead.
    #[inline]
    pub fn advise(&self, file: &std::fs::File, len: usize, cutoff: usize) {
        if len > cutoff && len <= MAX_BYTES {
            self.advise_mapping(file, len as u64);
        }
    }

    /// A sample missed, so subsequent mappings may have I/O in flight.
    pub fn active(&self) -> bool {
        self.cold.load(Relaxed)
    }

    // Hints can race. No correctness or ordering decision depends on them.
    fn needs_read_ahead(&self, miss: impl FnOnce() -> bool) -> bool {
        if self.active() {
            return true;
        }
        if self.remaining.try_update(Relaxed, Relaxed, |n| n.checked_sub(1)).is_err() {
            return false;
        }
        if miss() {
            self.cold.store(true, Relaxed);
            return true;
        }
        false
    }

    fn advise_mapping(&self, file: &std::fs::File, len: u64) {
        use rustix::fs::{Advice, fadvise};
        use rustix::io::{Errno, ReadWriteFlags, preadv2};
        use std::io::IoSliceMut;
        use std::num::NonZeroU64;

        if self.needs_read_ahead(|| {
            let mut byte = [0];
            preadv2(file, &mut [IoSliceMut::new(&mut byte)], 0, ReadWriteFlags::NOWAIT) == Err(Errno::AGAIN)
        }) {
            // Expansion needs the ELF header and usually a section table near
            // the end. Leave the middle of large unselected objects alone.
            if fadvise(file, 0, NonZeroU64::new(HEADER_WINDOW), Advice::WillNeed).is_ok()
                && let Some(start) = trailer_start(len)
            {
                let _ = fadvise(file, start, NonZeroU64::new(TRAILER_WINDOW), Advice::WillNeed);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ReadAhead;

    #[test]
    fn section_table_window_skips_pages_already_requested() {
        use super::trailer_start;
        assert_eq!(trailer_start(128 << 10), None);
        assert_eq!(trailer_start((128 << 10) + 1), Some(128 << 10));
        assert_eq!(trailer_start(192 << 10), Some(128 << 10));
        assert_eq!(trailer_start((192 << 10) + 1), Some(132 << 10));
        assert_eq!(trailer_start(1 << 20), Some(960 << 10));
    }

    #[test]
    fn warm_members_stop_after_sixteen_probes() {
        let members = ReadAhead::default();
        members.enable();
        for _ in 0..16 {
            assert!(!members.needs_read_ahead(|| false));
        }
        assert!(!members.needs_read_ahead(|| panic!("probe budget exhausted")));
    }

    #[test]
    fn a_late_miss_enables_advice_for_the_rest_of_this_link() {
        let members = ReadAhead::default();
        members.enable();
        for _ in 0..15 {
            assert!(!members.needs_read_ahead(|| false));
        }
        assert!(!members.active());
        assert!(members.needs_read_ahead(|| true));
        assert!(members.active());
        assert!(members.needs_read_ahead(|| panic!("already cold")));
        assert!(!ReadAhead::default().needs_read_ahead(|| panic!("disabled outside expansion")));
    }

    #[test]
    fn only_mapped_medium_members_can_start_read_ahead() {
        use super::MAX_BYTES;
        use std::io::{Seek, SeekFrom};
        use std::sync::atomic::Ordering::Relaxed;
        let members = ReadAhead::default();
        members.enable();
        let mut file = std::fs::File::open(std::env::current_exe().unwrap()).unwrap();
        file.seek(SeekFrom::Start(37)).unwrap();
        members.advise(&file, 16 << 10, 16 << 10);
        members.advise(&file, MAX_BYTES + 1, 16 << 10);
        assert_eq!(members.remaining.load(Relaxed), 16);
        members.advise(&file, MAX_BYTES, 16 << 10);
        assert_eq!(members.remaining.load(Relaxed), 15);
        assert_eq!(file.stream_position().unwrap(), 37);
    }
}
