//! GNU ld's executable-stack aggregate (`bfd_elf_size_dynamic_sections`).
//!
//! Contributors are the link's regular inputs that have sections: objects,
//! archive members and `-b binary` blobs, but not shared libraries,
//! `--just-symbols` files, COMMON storage or objects the linker made. An
//! input's `.note.GNU-stack` with SHF_EXECINSTR makes the stack executable;
//! an input without the note does too on targets whose BFD backend keeps
//! `elf_backend_default_execstack` (all but the few listed below). Only a
//! link where some input has the note, or `-z stack-size` was given, has a
//! stack header at all: PT_GNU_STACK in an image, `.note.GNU-stack` in a
//! relocatable output, so a partial link keeps "no input said" for the next.
//! The note is the first unallocated PROGBITS or NOTE section of the name,
//! which the parser records in `SectionFeatures` (an allocated one, which no
//! assembler writes, is not read as the note).
#![forbid(unsafe_code)]

use bald_elf_types::{
    EM_AARCH64, EM_LOONGARCH, EM_PPC64, EM_RISCV, SHT_NULL, SHT_REL, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX,
};
use bald_input_types::FileRef;

/// BFD backends defining `elf_backend_default_execstack` as 0 in 2.44:
/// AArch64, RISC-V, LoongArch, PowerPC64, ARC (both), IA-64, TILEPro,
/// TILE-Gx, Nios II, CRIS, PRU and KVX.
const NO_DEFAULT_EXECSTACK: [u16; 13] = [
    EM_AARCH64,
    EM_RISCV,
    EM_LOONGARCH,
    EM_PPC64,
    93,  // EM_ARC_COMPACT
    195, // EM_ARC_COMPACT2
    50,  // EM_IA_64
    188, // EM_TILEPRO
    191, // EM_TILEGX
    113, // EM_ALTERA_NIOS2
    76,  // EM_CRIS
    144, // EM_TI_PRU
    256, // EM_KVX
];

/// Whether an input without `.note.GNU-stack` asks for an executable stack
/// when linking for `machine`.
fn default_execstack(machine: u16) -> bool {
    !NO_DEFAULT_EXECSTACK.contains(&machine)
}

/// What GNU ld decides for a link without `-z execstack`/`-z noexecstack`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GnuStack<'link> {
    Absent,
    NonExecutable,
    /// The last missing note is reported only when it caused execution.
    Executable {
        missing: Option<&'link str>,
    },
}
impl<'link> GnuStack<'link> {
    pub fn header(self) -> bool {
        !matches!(self, Self::Absent)
    }
    pub fn exec(self) -> bool {
        matches!(self, Self::Executable { .. })
    }
    pub fn missing(self) -> Option<&'link str> {
        match self {
            Self::Executable { missing } => missing,
            Self::Absent | Self::NonExecutable => None,
        }
    }
    /// For partial links, an explicit request can add a header but cannot
    /// cancel an executable input note.
    pub fn with_partial_request(self, exec: bool) -> Self {
        match (self, exec) {
            (Self::Executable { .. }, _) => self,
            (_, true) => Self::Executable { missing: None },
            (_, false) => Self::NonExecutable,
        }
    }
}

/// Whether `file` takes part: a regular input with a section BFD would
/// create, not COMMON storage or a linker-made IR COMDAT holder.
fn contributes(file: FileRef<'_>) -> bool {
    let holder = file.e_machine == 0 && !file.comdat_groups.is_empty();
    file.common_storage.is_none()
        && !file.section_features.just_symbols()
        && !holder
        && file.sections.iter().any(|section| {
            !matches!(section.sh_type, SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_REL | SHT_RELA | SHT_SYMTAB_SHNDX)
        })
}

/// GNU ld's decision for `files` linked for `machine`. `stack_size` is
/// `-z stack-size`'s value (0 when absent); `notes_only` (mold's
/// `-z execstack-if-needed`) lets only an executable note decide.
pub fn gnu<'link>(files: &[FileRef<'link>], machine: u16, stack_size: u64, notes_only: bool) -> GnuStack<'link> {
    match verdict(files.iter().map(|&file| note(file)), default_execstack(machine) && !notes_only, stack_size) {
        Verdict::Absent => GnuStack::Absent,
        Verdict::NonExecutable => GnuStack::NonExecutable,
        Verdict::Executable { missing } => GnuStack::Executable { missing: missing.map(|index| files[index].name) },
    }
}

/// What one file says about the stack.
enum Note {
    /// It does not take part.
    Excluded,
    Missing,
    Plain,
    Executable,
}

fn note(file: FileRef<'_>) -> Note {
    if !contributes(file) {
        return Note::Excluded;
    }
    // The parser's header walk recorded the note.
    match file.section_features.stack_note() {
        Some(true) => Note::Executable,
        Some(false) => Note::Plain,
        None => Note::Missing,
    }
}

/// [`GnuStack`] with the position of the reported file.
enum Verdict {
    Absent,
    NonExecutable,
    Executable { missing: Option<usize> },
}

/// `implied` is whether a missing note asks for an executable stack.
fn verdict(notes: impl Iterator<Item = Note>, implied: bool, stack_size: u64) -> Verdict {
    let (mut plain, mut missing) = (false, None);
    for (index, note) in notes.enumerate() {
        match note {
            Note::Executable => return Verdict::Executable { missing: None },
            Note::Plain => plain = true,
            Note::Missing if implied => missing = Some(index),
            Note::Missing | Note::Excluded => {}
        }
    }
    if !plain && stack_size == 0 {
        Verdict::Absent
    } else if missing.is_some() {
        Verdict::Executable { missing }
    } else {
        Verdict::NonExecutable
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_requests_preserve_an_explicit_execution_note() {
        use GnuStack::{Absent, Executable, NonExecutable};
        let explicit = Executable { missing: None };
        assert_eq!(Absent.with_partial_request(false), NonExecutable);
        assert_eq!(Absent.with_partial_request(true), explicit);
        assert_eq!(NonExecutable.with_partial_request(true), explicit);
        assert_eq!(explicit.with_partial_request(false), explicit);
    }

    #[test]
    fn only_the_listed_backends_lack_the_default() {
        assert!(default_execstack(bald_elf_types::EM_X86_64));
        assert!(default_execstack(3)); // EM_386
        assert!(default_execstack(40)); // EM_ARM
        assert!(!default_execstack(EM_AARCH64));
        assert!(!default_execstack(EM_RISCV));
        assert!(!default_execstack(EM_PPC64));
    }
}
