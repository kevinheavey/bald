//! Source lines for a reference, read from an object's DWARF line table
//! with its relocations applied, as GNU ld (bfd_find_nearest_line) and
//! ld.lld (getSrcMsg) put them in undefined-symbol reports.
use crate::symbols::Symbols;
use bald_elf_types::{Arch, SHF_ALLOC};
use bald_input_types::{FileRef, SectionId};
use bald_source_lines::{LineTable, SECTIONS, SectionBases, SourceLine};
use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

/// The first file and section that has each wanted name.
type Definitions = rustc_hash::FxHashMap<Box<[u8]>, (usize, SectionId)>;

/// Each file's rows, parsed once, and its symbols by address.
#[derive(Default)]
pub struct LineCache {
    rows: RefCell<rustc_hash::FxHashMap<usize, Option<LineTable>>>,
    /// Each file's variables, read only for a reference in data.
    variables: RefCell<rustc_hash::FxHashMap<usize, Option<LineTable>>>,
    symbols: RefCell<rustc_hash::FxHashMap<usize, Rc<Symbols>>>,
    definitions: OnceCell<Definitions>,
    /// Searches for a definition so far.
    searches: Cell<usize>,
    /// Read legacy `.zdebug_*` tables too, as GNU ld does (ld.lld does not).
    zdebug: bool,
}

impl LineCache {
    /// A cache for `lld`'s reports, or for GNU ld's, which also read
    /// `.zdebug_*` tables.
    pub fn new(lld: bool) -> Self {
        Self { zdebug: !lld, ..Self::default() }
    }

    pub(crate) fn symbols(&self, files: &[FileRef<'_>], file: usize) -> Rc<Symbols> {
        self.symbols.borrow_mut().entry(file).or_insert_with(|| Rc::new(Symbols::of(files[file]))).clone()
    }

    /// The first file and section that defines a global `name`, one of
    /// `wanted`, which is asked for once there are many searches.
    #[cold]
    pub fn definition<'n, N: Iterator<Item = &'n [u8]>>(
        &self,
        files: &[FileRef<'_>],
        name: &[u8],
        wanted: impl FnOnce() -> N,
    ) -> Option<(usize, SectionId)> {
        /// So few searches cost less than an index.
        const FEW: usize = 4;
        let globals = || {
            files.iter().enumerate().flat_map(|(file, object)| {
                (object.first_global..object.symbols.len())
                    .map(move |index| (object.sym_name(&object.symbols[index]), file, index))
            })
        };
        let section = |file: usize, index| Some((file, files[file].sym_real_section(index)?));
        self.searches.set(self.searches.get() + 1);
        if self.searches.get() <= FEW {
            return globals().filter(|&(found, ..)| found == name).find_map(|(_, file, index)| section(file, index));
        }
        let definitions = self.definitions.get_or_init(|| {
            let wanted: rustc_hash::FxHashSet<&[u8]> = wanted().collect();
            let mut definitions = Definitions::default();
            for (name, file, index) in globals().filter(|(name, ..)| wanted.contains(name)) {
                if !definitions.contains_key(name)
                    && let Some(place) = section(file, index)
                {
                    definitions.insert(name.into(), place);
                }
            }
            definitions
        });
        definitions.get(name).copied()
    }

    pub(crate) fn find(
        &self,
        files: &[FileRef<'_>],
        (file, section, offset): (usize, usize, u64),
    ) -> Option<SourceLine> {
        let object = &files[file];
        let mut rows = self.rows.borrow_mut();
        let table = rows.entry(file).or_insert_with(|| read(object, self.zdebug, LineTable::read));
        if let Some(line) = table.as_ref()?.find(section, offset) {
            return Some(line);
        }
        // An initializer has no row: its line is the variable's.
        let variable = self.symbols(files, file).enclosing(section, offset)?;
        let mut variables = self.variables.borrow_mut();
        let table = variables.entry(file).or_insert_with(|| read(object, self.zdebug, LineTable::variables));
        table.as_ref()?.declared_at(section, object.symbols[variable].st_value)
    }
}

/// `name`'s bytes with every relocation applied: a reference into an
/// allocated section takes its address in `bases` plus its offset; one into a
/// debug section its offset in that section.
fn relocated(object: &FileRef<'_>, name: &[u8], bases: &SectionBases, zdebug: bool) -> Option<Vec<u8>> {
    let legacy = |found: &[u8]| zdebug && found.strip_prefix(b".z").is_some_and(|rest| rest == &name[1..]);
    let index = (0..object.sections.len()).find(|&i| {
        let found = object.section_name(&object.sections[i]);
        found == name || legacy(found)
    })?;
    let mut bytes = object.section_bytes(index).ok()?.to_vec();
    let arch = Arch::from_machine_class(object.e_machine, object.elf32)?;
    let Ok(relocations) = object.relas_for(index) else { return Some(bytes) };
    for relocation in relocations {
        let (width, operation) = match absolute_width(arch, relocation.rtype()) {
            Some(width) => (width, Operation::Set),
            None => match label_arithmetic(arch, relocation.rtype()) {
                Some(found) => found,
                None => continue,
            },
        };
        let at = usize::try_from(relocation.r_offset).ok()?;
        let field = bytes.get_mut(at..)?.get_mut(..width)?;
        let read = |field: &[u8]| {
            let mut value = 0u64;
            for (index, &byte) in field.iter().enumerate() {
                let shift = if object.big_endian { 8 * (field.len() - 1 - index) } else { 8 * index };
                value |= u64::from(byte) << shift;
            }
            value
        };
        // REL targets keep the addend in the field.
        let addend = if arch.uses_rela() { relocation.r_addend as u64 } else { read(field) };
        let symbol = relocation.sym() as usize;
        // A relocation naming no symbol (a damaged object) leaves the
        // section unread: the diagnostic goes without a source line.
        let value = object.symbols.get(symbol)?.st_value;
        let base = match object.sym_real_section(symbol) {
            Some(id) if object.sections[id.index()].sh_flags & SHF_ALLOC == 0 => value,
            Some(id) => bases.base(id.index())?.wrapping_add(value),
            None => value,
        };
        let value = base.wrapping_add(addend);
        let value = match operation {
            Operation::Set => value,
            Operation::Add => read(field).wrapping_add(value),
            Operation::Subtract => read(field).wrapping_sub(value),
        };
        for (index, byte) in field.iter_mut().enumerate() {
            let shift = if object.big_endian { 8 * (width - 1 - index) } else { 8 * index };
            *byte = (value >> shift) as u8;
        }
    }
    Some(bytes)
}

/// Read `object`'s debug sections with [`LineTable::read`] or
/// [`LineTable::variables`].
fn read(
    object: &FileRef<'_>,
    zdebug: bool,
    parse: impl FnOnce([Vec<u8>; SECTIONS.len()], bool, SectionBases) -> LineTable,
) -> Option<LineTable> {
    let bases = SectionBases::new(
        (object.sections.iter()).map(|section| if section.sh_flags & SHF_ALLOC == 0 { 0 } else { section.sh_size }),
    );
    let data = SECTIONS.map(|name| relocated(object, name, &bases, zdebug).unwrap_or_default());
    (!data[2].is_empty()).then(|| parse(data, object.big_endian, bases))
}

/// What a relocation does with its symbol's value.
enum Operation {
    Set,
    Add,
    Subtract,
}

/// The width of a relocation that adds a label to its field or subtracts one,
/// as RISC-V and LoongArch write the lengths and advances of a line table
/// whose code relaxation may shorten.
fn label_arithmetic(arch: Arch, rtype: u32) -> Option<(usize, Operation)> {
    use bald_elf_loongarch as loongarch;
    use bald_elf_types as elf;
    let (add, subtract) = if matches!(arch, Arch::LoongArch64 | Arch::LoongArch32) {
        (
            [loongarch::R_LARCH_ADD8, loongarch::R_LARCH_ADD16, loongarch::R_LARCH_ADD32, loongarch::R_LARCH_ADD64],
            [loongarch::R_LARCH_SUB8, loongarch::R_LARCH_SUB16, loongarch::R_LARCH_SUB32, loongarch::R_LARCH_SUB64],
        )
    } else if arch.is_riscv() {
        (
            [elf::R_RISCV_ADD8, elf::R_RISCV_ADD16, elf::R_RISCV_ADD32, elf::R_RISCV_ADD64],
            [elf::R_RISCV_SUB8, elf::R_RISCV_SUB16, elf::R_RISCV_SUB32, elf::R_RISCV_SUB64],
        )
    } else {
        return None;
    };
    let width = |types: [u32; 4]| types.iter().position(|&known| known == rtype).map(|index| 1 << index);
    match (width(add), width(subtract)) {
        (Some(width), _) => Some((width, Operation::Add)),
        (None, Some(width)) => Some((width, Operation::Subtract)),
        (None, None) => None,
    }
}

/// The width of an absolute data relocation `rtype` on `arch`, if it is one.
pub fn absolute_width(arch: Arch, rtype: u32) -> Option<usize> {
    use bald_elf_types::{
        R_386_32, R_AARCH64_ABS32, R_AARCH64_ABS64, R_ARM_ABS32, R_RISCV_32, R_RISCV_64, R_X86_64_32, R_X86_64_32S,
        R_X86_64_64,
    };
    let (word, dword) = match arch {
        Arch::X86_64 | Arch::X32 => {
            if rtype == R_X86_64_32S {
                return Some(4);
            }
            (R_X86_64_32, R_X86_64_64)
        }
        Arch::X86 => (R_386_32, u32::MAX),
        Arch::Amdgpu => (bald_elf_amdgpu::R_AMDGPU_ABS32, bald_elf_amdgpu::R_AMDGPU_ABS64),
        Arch::Aarch64 | Arch::Aarch64Be => (R_AARCH64_ABS32, R_AARCH64_ABS64),
        Arch::Arm | Arch::ArmBe => (R_ARM_ABS32, u32::MAX),
        Arch::Riscv64 | Arch::Riscv64Be | Arch::Riscv32 | Arch::Riscv32Be => (R_RISCV_32, R_RISCV_64),
        Arch::LoongArch64 | Arch::LoongArch32 => (bald_elf_loongarch::R_LARCH_32, bald_elf_loongarch::R_LARCH_64),
        Arch::Ppc32 => {
            if rtype == bald_elf_ppc32::R_PPC_UADDR32 {
                return Some(4);
            }
            (bald_elf_ppc32::R_PPC_ADDR32, u32::MAX)
        }
        Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 => {
            (bald_elf_ppc64::R_PPC64_ADDR32, bald_elf_ppc64_abi::R_PPC64_ADDR64)
        }
        Arch::Sparc64 => {
            if rtype == bald_elf_sparc64::R_SPARC_UA32 {
                return Some(4);
            }
            if rtype == bald_elf_sparc64::R_SPARC_UA64 {
                return Some(8);
            }
            (bald_elf_sparc64::R_SPARC_32, bald_elf_sparc64::R_SPARC_64)
        }
        Arch::S390x => (bald_elf_s390x::R_390_32, bald_elf_types::R_390_64),
        Arch::Sh4 | Arch::Sh4Be => (bald_elf_sh4::R_SH_DIR32, u32::MAX),
        Arch::M68k => (bald_elf_m68k::R_68K_32, u32::MAX),
    };
    if rtype == word {
        Some(4)
    } else if rtype == dword {
        Some(8)
    } else {
        None
    }
}
