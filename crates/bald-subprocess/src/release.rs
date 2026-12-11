//! The waiting parent's file pages, dropped while the link runs.
//!
//! The build waits for the fork parent to exit, and the kernel tears down
//! its address space before reporting the exit: among it the program text
//! and libraries the parent faulted in, thousands of page-table entries. A
//! Firedancer unit test's parent spent 256-512 us there, on the build's
//! critical path; 128-256 us after dropping them. The parent is idle while
//! the child links, so it drops those entries then. File pages that were
//! never written refault unchanged from the page cache; the few the parent
//! runs on afterwards cost a fault or two.

/// Drop this process's page-table entries for every loaded object's
/// unwritable segments: text and read-only data, which nothing writes.
/// (Relocated data made read-only afterwards lies in writable segments.)
pub(crate) fn release_file_pages() {
    // SAFETY: the callback only reads the program headers it is given.
    unsafe { libc::dl_iterate_phdr(Some(release_object), std::ptr::null_mut()) };
}

unsafe extern "C" fn release_object(
    info: *mut libc::dl_phdr_info,
    _size: libc::size_t,
    _data: *mut libc::c_void,
) -> i32 {
    // SAFETY: the loader passes a valid record whose headers stay mapped.
    let info = unsafe { &*info };
    if info.dlpi_phdr.is_null() {
        return 0;
    }
    // SAFETY: `dlpi_phnum` headers start at `dlpi_phdr`.
    let headers = unsafe { std::slice::from_raw_parts(info.dlpi_phdr, usize::from(info.dlpi_phnum)) };
    // The vDSO is the kernel's, not a file mapping.
    // SAFETY: `dlpi_name` is null or a NUL-terminated name.
    if !info.dlpi_name.is_null()
        && unsafe { std::ffi::CStr::from_ptr(info.dlpi_name) }.to_bytes().starts_with(b"linux-vdso")
    {
        return 0;
    }
    for (start, end) in unwritable_pages(info.dlpi_addr as usize, headers) {
        // SAFETY: the range lies in one of this process's file mappings
        // that nothing writes; dropping its pages only costs refaults.
        unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_DONTNEED) };
    }
    0
}

/// The page ranges of `headers`' loadable, unwritable segments, at `base`.
/// Each range is shrunk to whole pages the segment alone covers: a page it
/// shares with a writable neighbour keeps its entries.
fn unwritable_pages(base: usize, headers: &[libc::Elf64_Phdr]) -> impl Iterator<Item = (usize, usize)> + '_ {
    const PAGE: usize = 4096;
    headers.iter().filter(|header| header.p_type == libc::PT_LOAD && header.p_flags & libc::PF_W == 0).filter_map(
        move |header| {
            let start = base.checked_add(usize::try_from(header.p_vaddr).ok()?)?;
            let end = start.checked_add(usize::try_from(header.p_memsz).ok()?)?;
            let (start, end) = (start.div_ceil(PAGE) * PAGE, end / PAGE * PAGE);
            (start < end).then_some((start, end))
        },
    )
}

#[cfg(test)]
mod tests {
    use super::unwritable_pages;

    fn header(p_type: u32, p_flags: u32, p_vaddr: u64, p_memsz: u64) -> libc::Elf64_Phdr {
        libc::Elf64_Phdr { p_type, p_flags, p_offset: 0, p_vaddr, p_paddr: 0, p_filesz: 0, p_memsz, p_align: 4096 }
    }

    #[test]
    fn only_whole_pages_of_unwritable_segments_are_released() {
        let headers = [
            header(libc::PT_PHDR, libc::PF_R, 0x40, 0x100),
            header(libc::PT_LOAD, libc::PF_R, 0, 0x2345),
            header(libc::PT_LOAD, libc::PF_R | libc::PF_X, 0x2345, 0x5000),
            header(libc::PT_LOAD, libc::PF_R | libc::PF_W, 0x8000, 0x3000),
            header(libc::PT_LOAD, libc::PF_R, 0xb800, 0x100),
            header(libc::PT_GNU_RELRO, libc::PF_R, 0x8000, 0x1000),
        ];
        let ranges: Vec<_> = unwritable_pages(0x10000, &headers).collect();
        assert_eq!(ranges, [(0x10000, 0x12000), (0x13000, 0x17000)]);
    }

    #[test]
    fn this_process_releases_its_text_and_keeps_running() {
        super::release_file_pages();
        assert_eq!(std::hint::black_box(2) + 2, 4);
    }
}
