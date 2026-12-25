//! The sections that end the code and the initialized data of an image, for names such as `etext` and `_edata`.
use bald_arithmetic::align_up_pow2;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};

/// Large sections of x86-64, which follow the ordinary data and BSS.
const LARGE: u64 = 1 << 28;

/// The rank of a section that an option puts at an address of its own, which no name of the image follows.
const ELSEWHERE: u16 = 99;

/// The sections with memory of their own in the image of a link in GNU mode without a script, in their order.
/// A `.tbss` takes no room in the image.
pub fn image<'a>(outsecs: &'a [OutputSection], order: &[OutputSectionId]) -> Vec<&'a OutputSection> {
    let mut image = Vec::new();
    let mut index = 0;
    while index < order.len() {
        let section = &outsecs[order[index].index()];
        let vacant = section.flags & SHF_TLS != 0 && section.is_nobits();
        if section.flags & SHF_ALLOC != 0 && section.size != 0 && !vacant && section.rank != ELSEWHERE {
            image.push(section);
        }
        index += 1;
    }
    image
}

/// The sections of the image in their order. For a script, `default_precedes` says whether GNU ld's default script
/// comes before it.
pub fn placed<'a>(
    outsecs: &'a [OutputSection],
    order: &[OutputSectionId],
    lld: bool,
    default_precedes: Option<bool>,
) -> Vec<&'a OutputSection> {
    if !lld && default_precedes.is_none() {
        return image(outsecs, order);
    }
    described(outsecs, order, lld, default_precedes)
}

/// `placed` in LLD mode or for a script.
fn described<'a>(
    outsecs: &'a [OutputSection],
    order: &[OutputSectionId],
    lld: bool,
    default_precedes: Option<bool>,
) -> Vec<&'a OutputSection> {
    order
        .iter()
        .map(|section| &outsecs[*section])
        .filter(|s| {
            s.flags & SHF_ALLOC != 0
                // Retained empty descriptions, including assignment-only
                // markers after BSS, establish LLD's image cursor too.
                && (s.size != 0 || lld && s.script_index().is_some())
                && !(s.flags & SHF_TLS != 0 && s.is_nobits())
                && (lld || s.rank != ELSEWHERE && !(default_precedes == Some(true) && s.script_index().is_some()))
        })
        .collect()
}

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

/// Where the code, the initialized data and the image end, and the zero-filled data starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ends {
    pub code: u64,
    pub data: u64,
    pub bss: u64,
    pub image: u64,
}

/// The ends of an ordinary x86-64 image with data in GNU mode: without a script, and with no address that an option
/// chose. `bss` is the `.bss` description, which can be empty and then has no address of its own.
pub fn stocked(image: &[&OutputSection], bss: Option<&OutputSection>, relro: (u64, u64)) -> Option<Ends> {
    let file = image[last_initialized(image, (Arch::X86_64, false), relro, |_| true)?];
    if file.flags & SHF_WRITE == 0 {
        return None;
    }
    let code = image[last_code(image)?];
    let last = image[image.len() - 1];
    let data = file.addr + file.size;
    let end = last.addr + last.size;
    let next = data.max(relro.1);
    let (start, stop) = match bss {
        None => (next, end),
        Some(bss) if bss.size != 0 => (bss.addr, end),
        Some(bss) => {
            let start = if bss.addr == 0 { align_up_pow2(next, bss.align.max(1)) } else { bss.addr };
            // `_end` follows an empty `.bss` too.
            (start, if last.rank < bss.rank && !large_data(last) { start } else { end })
        }
    };
    Some(Ends { code: code.addr + code.size, data, bss: start, image: stop })
}

/// `stocked` if it covers the image, and otherwise the same values from the general code.
pub fn proved(
    general: (u64, u64, u64, u64),
    image: &[&OutputSection],
    bss: Option<&OutputSection>,
    relro: (u64, u64),
) -> (u64, u64, u64, u64) {
    // `_edata` lies before a `.bss` with contents in the file.
    if let Some(bss) = bss
        && bss.size != 0
        && !bss.is_nobits()
    {
        return general;
    }
    match stocked(image, bss, relro) {
        Some(ends) => (ends.code, ends.data, ends.bss, ends.image),
        None => general,
    }
}

/// Large data follows `.bss`.
#[inline]
fn large_data(section: &OutputSection) -> bool {
    !ordinary(section, Arch::X86_64) && section.flags & SHF_EXECINSTR == 0
}
