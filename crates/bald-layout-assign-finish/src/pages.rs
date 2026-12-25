//! The alignment that program headers state.
use bald_elf_types::Arch;
use bald_layout_placement::Segment;

/// The page size for the headers of an image that was placed with pages of `page` bytes, or 1 if it is `unpaged`. On
/// x86 a common page size only affects the placement, not the alignment that the backend states by default. `asked` says
/// that the link states the page itself. Segments with a larger alignment of their own still raise it.
pub fn stated(segments: &mut [Segment], page: u64, unpaged: bool, asked: bool, arch: Arch) -> u64 {
    if unpaged {
        return 1;
    }
    let load_align = if asked || !arch.is_x86_family() { page } else { arch.default_max_page_size() };
    if load_align < page {
        let mut index = 0;
        while index < segments.len() {
            let segment = &mut segments[index];
            if segment.align > load_align {
                segment.align = page.max(segment.align);
            }
            index += 1;
        }
    }
    load_align
}
