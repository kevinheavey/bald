//! The default script's empty data run, including its DATA_SEGMENT_END replay.
use bald_args_elf::Magic;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{Arch, PF_R, PF_W};
use bald_layout_control::SeparateCode;

#[derive(Clone, Copy)]
pub struct Cursor {
    pub arch: Arch,
    pub magic: Magic,
    pub separate: SeparateCode,
    pub page: u64,
    pub common_page: u64,
    /// GNU ld starts the empty data segment at a page, whatever precedes it.
    pub drops_skew: bool,
}
impl Cursor {
    pub fn new(
        arch: Arch,
        magic: Magic,
        control: &bald_layout_control::LayoutControl,
        page: u64,
        common_page: u64,
        drops_skew: bool,
    ) -> Self {
        Self { arch, magic, separate: control.builtin_separate_code(arch, false), page, common_page, drops_skew }
    }

    /// Empty data and the aligned BSS description retain separate logical
    /// cursors even when --section-start moves the emitted BSS elsewhere.
    pub fn bounds(self, address: u64, previous_flags: u32, bss_alignment: u64) -> (u64, u64) {
        let data = if self.magic == Magic::Normal
            && self.arch.is_x86_family()
            && !self.drops_skew
            && (previous_flags == PF_R || self.separate == SeparateCode::Off && previous_flags != 0)
        {
            // A real read-only description preserves DATA_SEGMENT_ALIGN's
            // skew. Without permission separation the text shares that
            // cursor. With no initialized output there is no skew to keep.
            let page = self.page.max(1);
            align_up(address, page) + (address & (page - 1))
        } else {
            self.at(address, previous_flags)
        };
        (data, align_up(data, bss_alignment.max(1)))
    }

    /// Where the data segment starts, and ends, with neither data nor BSS.
    /// In x86-64 images GNU ld drops the skew then, unless aligning `_end`
    /// to a word has given the segment a size. In i386 ones it keeps it.
    pub fn empty(self, address: u64, previous_flags: u32) -> u64 {
        if self.arch != Arch::X86 && address.is_multiple_of(self.arch.word_size()) {
            self.at(address, previous_flags)
        } else {
            self.bounds(address, previous_flags, 1).0
        }
    }

    /// The empty executable description precedes DATA_SEGMENT_ALIGN.
    pub fn text_end(self, address: u64) -> u64 {
        if self.separate == SeparateCode::Off { address } else { self.at(address, PF_R | bald_elf_types::PF_X) }
    }

    pub fn at(self, address: u64, previous_flags: u32) -> u64 {
        let page = self.page.max(1);
        if self.magic == Magic::OMagic {
            return address;
        }
        if self.arch.is_x86_family() {
            // GNU's empty x86 data run is replayed at the common-page
            // boundary selected by DATA_SEGMENT_END's page-saving pass.
            let common = self.common_page.max(1).min(page);
            return align_up(address, page) + ((address.wrapping_add(common - 1)) & (page - common));
        }
        // Use the same permission transition as a real data section. NMAGIC
        // also preserves dot's offset when it advances to the data page.
        let separate = if self.magic == Magic::NMagic { SeparateCode::Off } else { self.separate };
        super::next_segment_start(separate, previous_flags, PF_R | PF_W, address, 0, page).map_or(u64::MAX, |v| v.0)
    }
}

impl Default for Cursor {
    fn default() -> Self {
        Self {
            arch: Arch::X86_64,
            magic: Magic::Normal,
            separate: SeparateCode::Loadable,
            page: 4096,
            common_page: 4096,
            drops_skew: false,
        }
    }
}

/// Page size for the GNU data-segment page-saving retry.
pub const PAGE_SAVING_SIZE: u64 = 4096;

/// GNU DATA_SEGMENT_END retries DATA_SEGMENT_ALIGN without skew if it saves a page.
pub fn page_saving_start(
    sections: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    before: u64,
    current: u64,
) -> u64 {
    let page = PAGE_SAVING_SIZE;
    let end = |start| {
        order.iter().fold(start, |at, id| {
            let section = &sections[*id];
            if section.flags & bald_elf_types::SHF_TLS != 0 && section.is_nobits() {
                at
            } else {
                align_up(at, section.align.max(1)).saturating_add(section.size)
            }
        })
    };
    let pages = |start| align_up(end(start), page).saturating_sub(start & !(page - 1));
    let candidate = align_up(before, page);
    if pages(candidate) < pages(current) { candidate } else { current }
}

#[cfg(test)]
mod tests {
    use super::{Arch, Cursor, PF_R};

    /// `_edata` as GNU ld 2.42 puts it behind read-only data that ends at `address`.
    #[test]
    fn an_empty_segment_drops_its_skew_only_on_x86_64_and_from_a_word() {
        for (arch, address, edata) in [
            (Arch::X86_64, 0x40_2008, 0x40_3000),
            (Arch::X86_64, 0x40_3001, 0x40_4001),
            (Arch::X86, 0x804_a008, 0x804_b008),
        ] {
            assert_eq!(Cursor { arch, ..Cursor::default() }.empty(address, PF_R), edata, "{arch:?} {address:#x}");
        }
    }
}
