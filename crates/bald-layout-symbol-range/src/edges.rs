//! The sections that end the code and the initialized data of an image, for names such as `etext` and `_edata`.
use bald_elf_types::{Arch, SHF_EXECINSTR};
use bald_layout_merge_types::OutputSection;

/// Large sections of x86-64, which follow the ordinary data and BSS.
const LARGE: u64 = 1 << 28;

/// The index of the section that ends the first run of code, as in GNU ld's script.
#[inline]
pub fn last_code(image: &[&OutputSection]) -> Option<usize> {
    let mut last = None;
    let mut index = 0;
    while index < image.len() {
        if image[index].flags & SHF_EXECINSTR != 0 {
            last = Some(index);
        } else if last.is_some() {
            break;
        }
        index += 1;
    }
    last
}

/// Whether a section is not large. Only x86-64 has large ones.
#[inline]
pub fn ordinary(section: &OutputSection, arch: Arch) -> bool {
    arch != Arch::X86_64 || section.flags & LARGE == 0
}

/// Whether a section has initialized contents that can end the data. GNU ld's `_edata` skips RELRO sections, which
/// lie before the data. The slots of a lazy GOT lie behind the RELRO range, even if its header is in there.
#[inline]
pub fn initialized(section: &OutputSection, (arch, lld): (Arch, bool), relro: (u64, u64)) -> bool {
    let protected = !lld && relro.0 <= section.addr && section.addr < relro.1 && section.size <= relro.1 - section.addr;
    !section.is_nobits() && !protected && ordinary(section, arch)
}

/// The index of the last section that is `initialized` and that `counts` accepts.
#[inline]
pub fn last_initialized(
    image: &[&OutputSection],
    target: (Arch, bool),
    relro: (u64, u64),
    counts: impl Fn(&OutputSection) -> bool,
) -> Option<usize> {
    let mut index = image.len();
    while index > 0 {
        index -= 1;
        if initialized(image[index], target, relro) && counts(image[index]) {
            return Some(index);
        }
    }
    None
}
