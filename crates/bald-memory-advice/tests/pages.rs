#![cfg(all(target_os = "linux", target_pointer_width = "64"))]
use bald_memory_advice::pages::{input_discard_chunks, page_size, populate_read};
use std::fs::File;
use std::os::unix::fs::FileExt;

#[test]
fn populate_read_preserves_unaligned_and_empty_input() {
    let page = page_size();
    let bytes = vec![0x6d; 3 * page + 2];
    populate_read(&[]);
    populate_read(&bytes[1..bytes.len() - 1]);
    assert!(bytes.iter().all(|&byte| byte == 0x6d));
}

#[test]
fn input_discard_coalesces_owned_pages_without_crossing_gaps() {
    assert_eq!(
        input_discard_chunks(vec![(0x4000, 1), (0x1000, 1), (0x2000, 4095)], 4096),
        [(0x1000, 8192), (0x4000, 4096)]
    );
    assert_eq!(input_discard_chunks(vec![(0x1000, 8192), (0x2000, 8192)], 4096), [(0x1000, 12288)]);
    assert_eq!(input_discard_chunks(vec![(0x1000, 1), (0x3000, 1)], 4096), [(0x1000, 4096), (0x3000, 4096)]);
    assert_eq!(input_discard_chunks(vec![(0x1000, 1), (0x2000, 1)], 0), [(0x1000, 1), (0x2000, 1)]);
    for page in [4096usize, 65536] {
        let start = 2 * page;
        assert_eq!(
            input_discard_chunks(vec![(start, 32 << 20), (start + (32 << 20), 1)], page),
            [(start, 32 << 20), (start + (32 << 20), page)]
        );
    }
}

#[test]
fn coalesced_discard_refaults_adjacent_files_with_partial_last_pages() {
    use nix::sys::memfd::{MFdFlags, memfd_create};
    let page = page_size();
    assert!(page.is_power_of_two());
    let mut files = Vec::new();
    for i in 0..2usize {
        let fd = memfd_create(c"bald-adjacent-discard", MFdFlags::MFD_CLOEXEC).unwrap();
        let file = File::from(fd);
        file.set_len((page - 1) as u64).unwrap();
        file.write_all_at(&[17 + i as u8], 0).unwrap();
        file.write_all_at(&[31 + i as u8], (page - 2) as u64).unwrap();
        files.push(file);
    }
    // Reserve the complete interval first: MAP_FIXED replaces only pages
    // this test owns, never another thread's mappings.
    use memmap2::{MmapMut, MmapRaw, UncheckedAdvice};
    use nix::sys::mman::{MapFlags, ProtFlags, mmap};
    use std::num::NonZeroUsize;
    let owned = MmapRaw::from(MmapMut::map_anon(2 * page).unwrap());
    let base = owned.as_ptr() as usize;
    let mut maps = Vec::new();
    for (i, file) in files.iter().enumerate() {
        let at = NonZeroUsize::new(base + i * page).unwrap();
        // SAFETY: the raw reservation owns both pages with no live views.
        // Only this test can modify the files or change their lengths.
        let map = unsafe {
            mmap(
                Some(at),
                NonZeroUsize::new(page).unwrap(),
                ProtFlags::PROT_READ,
                MapFlags::MAP_FIXED | MapFlags::MAP_PRIVATE,
                file,
                0,
            )
        }
        .unwrap();
        assert_eq!(map.as_ptr() as usize, at.get());
        maps.push(map);
    }
    let check = || {
        for (i, map) in maps.iter().enumerate() {
            // SAFETY: these bytes are within that file and its live mapping.
            let bytes = unsafe { std::slice::from_raw_parts(map.as_ptr().cast::<u8>(), page - 1) };
            assert_eq!(bytes[0], 17 + i as u8);
            assert_eq!(bytes[page - 2], 31 + i as u8);
        }
    };
    check();
    let chunks = input_discard_chunks(maps.iter().map(|p| (p.as_ptr() as usize, page - 1)).collect(), page);
    assert_eq!(chunks, [(base, 2 * page)]);
    // SAFETY: the entire reservation now contains stable file pages, and
    // the references used by the first check ended before the discard.
    unsafe { owned.unchecked_advise(UncheckedAdvice::DontNeed) }.unwrap();
    check();
}
