//! Source lines for a reference, read from an object's DWARF line table
//! with its relocations applied, as GNU ld (bfd_find_nearest_line) and
//! ld.lld (getSrcMsg) put them in undefined-symbol reports.
use crate::symbols::Symbols;
use bald_elf_types::{Arch, SHF_ALLOC};
use bald_input_types::FileRef;
use bald_source_lines::{LineTable, SECTIONS, SectionBases, SourceLine};
use std::cell::RefCell;
use std::rc::Rc;

/// Each file's rows, parsed once, and its symbols by address.
#[derive(Default)]
pub struct LineCache {
    rows: RefCell<rustc_hash::FxHashMap<usize, Option<LineTable>>>,
    /// Each file's variables, read only for a reference in data.
    variables: RefCell<rustc_hash::FxHashMap<usize, Option<LineTable>>>,
    symbols: RefCell<rustc_hash::FxHashMap<usize, Rc<Symbols>>>,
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

    pub(crate) fn find(
        &self,
        files: &[FileRef<'_>],
        (file, section, offset): (usize, usize, u64),
    ) -> Option<SourceLine> {
        let object = &files[file];
        let mut rows = self.rows.borrow_mut();
        let table = rows.entry(file).or_insert_with(|| read(object, self.zdebug, LineTable::read));
        if let Some(line) = table.as_ref()?.find(section, offset) {
            return Some(line.clone());
        }
        // An initializer has no row: its line is the variable's.
        let variable = self.symbols(files, file).enclosing(section, offset)?;
        let mut variables = self.variables.borrow_mut();
        let table = variables.entry(file).or_insert_with(|| read(object, self.zdebug, LineTable::variables));
        table.as_ref()?.declared_at(section, object.symbols[variable].st_value).cloned()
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
        let Some(width) = bald_output_debug_relocs::absolute_width(arch, relocation.rtype()) else { continue };
        let at = usize::try_from(relocation.r_offset).ok()?;
        let field = bytes.get_mut(at..at + width)?;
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
    parse: impl FnOnce(&[Vec<u8>; SECTIONS.len()], bool, SectionBases) -> LineTable,
) -> Option<LineTable> {
    let bases = SectionBases::new(
        (object.sections.iter()).map(|section| if section.sh_flags & SHF_ALLOC == 0 { 0 } else { section.sh_size }),
    );
    let data = SECTIONS.map(|name| relocated(object, name, &bases, zdebug).unwrap_or_default());
    (!data[2].is_empty()).then(|| parse(&data, object.big_endian, bases))
}
