use bald_elf_types::{SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHF_MERGE, SHF_TLS, SHF_WRITE};
use bald_layout_merge_types::OutputSection;

const PRIVATE: u64 = bald_layout_bin_chunks::PRIVATE_FLAGS;
#[inline]
pub fn add(osec: &mut OutputSection, flags: u64, entsize: u64, machine: u16, relocatable: bool, lld: bool) {
    // BFD copies private flags from the first contributor, including
    // empty sections; size is not a valid first-contributor test.
    let private = PRIVATE;
    let preserve_private = relocatable && !lld;
    if preserve_private && !osec.inputs.any() {
        osec.flags = (osec.flags & !private) | (flags & private);
    }
    osec.inputs.add_ordinary();
    osec.flags |= flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR | SHF_TLS);
    if lld {
        osec.flags |= flags & private;
    }
    if machine == bald_elf_types::EM_X86_64 && !preserve_private {
        osec.flags |= flags & 0x1000_0000;
    }
    let size = osec.size;
    add_elements((&mut osec.flags, &mut osec.entsize), size, flags, entsize, relocatable, preserve_private);
}

/// The element metadata of an output holding `size` bytes so far. It lasts
/// while every contributor to a nonempty output agrees on it.
#[inline(always)]
fn add_elements(
    (output, output_entsize): (&mut u64, &mut u64),
    size: u64,
    flags: u64,
    entsize: u64,
    relocatable: bool,
    preserve_private: bool,
) {
    let private = PRIVATE;
    if relocatable || flags & SHF_MERGE != 0 || *output_entsize != 0 {
        let merge = SHF_MERGE | bald_elf_types::SHF_STRINGS;
        let differs = *output & merge != flags & merge || (flags & SHF_MERGE != 0 && *output_entsize != entsize);
        if size == 0 {
            (*output, *output_entsize) = (*output & !merge, 0);
        }
        *output |= flags
            & if relocatable { !SHF_COMPRESSED & if preserve_private { !private } else { u64::MAX } } else { merge };
        *output_entsize = (*output_entsize).max(entsize);
        if size != 0 && differs {
            (*output, *output_entsize) = (*output & !merge, 0);
        }
    }
}

/// The `SHF_MERGE` and `SHF_STRINGS` flags and entry size that `add` gives a
/// final link's output, one contributor at a time.
#[derive(Clone, Copy, Default)]
pub struct Elements {
    pub flags: u64,
    pub entsize: u64,
    size: u64,
}
impl Elements {
    pub fn add(&mut self, flags: u64, entsize: u64, size: u64) {
        add_elements((&mut self.flags, &mut self.entsize), self.size, flags, entsize, false, false);
        self.size = self.size.saturating_add(size);
    }
}
