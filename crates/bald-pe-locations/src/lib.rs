//! Where a COFF object refers to or defines a symbol, as lld's reports say
//! it: the source line its CodeView or DWARF names, the object and the
//! enclosing function. Everything here runs only to describe a problem.
mod codeview;

use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32,
    IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_SECREL, IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR64,
    IMAGE_REL_ARM64_SECREL, IMAGE_REL_I386_DIR32, IMAGE_REL_I386_SECREL, IMAGE_SYM_CLASS_EXTERNAL,
    IMAGE_SYM_CLASS_STATIC, Symbol,
};
use bald_pe_names::Spelling;
use bald_source_lines::{LineTable, SECTIONS, SectionBases};
use rustc_hash::FxHashMap;
use std::cell::OnceCell;
use std::fmt::Write as _;

/// How many references to one symbol a report lists, as in lld.
pub const SHOWN: usize = 3;

/// A place in an object: a 0-based section and an offset into it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Site {
    pub section: usize,
    pub offset: u32,
}

/// The place `symbol` defines, if it is in a section.
pub fn definition(symbol: &Symbol) -> Option<Site> {
    let section = usize::try_from(symbol.section_number).ok()?.checked_sub(1)?;
    Some(Site { section, offset: symbol.value })
}

/// One name's uses: the first [`SHOWN`] in input order, and how many in all.
#[derive(Default)]
pub struct References {
    sites: Vec<(usize, Site)>,
    count: usize,
    objects: Vec<usize>,
}

impl References {
    pub fn push(&mut self, object: usize, site: Site) {
        if self.sites.len() < SHOWN {
            self.sites.push((object, site));
        }
        self.count += 1;
        if self.objects.last() != Some(&object) {
            self.objects.push(object);
        }
    }

    /// Add a later object's uses.
    pub fn append(&mut self, later: Self) {
        self.sites.extend(later.sites);
        self.sites.truncate(SHOWN);
        self.count += later.count;
        self.objects.extend(later.objects);
    }

    /// The objects with a use, in input order.
    pub fn objects(&self) -> &[usize] {
        &self.objects
    }
}

/// A link's objects, whose line tables are read when first asked for.
pub struct Locations<'a> {
    objects: &'a [CoffObject<'a>],
    spelling: Spelling,
    lines: std::cell::RefCell<FxHashMap<usize, std::rc::Rc<Lines<'a>>>>,
}

#[derive(Default)]
struct Lines<'a> {
    codeview: OnceCell<codeview::Lines<'a>>,
    dwarf: OnceCell<LineTable>,
    /// Functions and variables as (section, offset, symbol), sorted.
    named: OnceCell<Vec<(usize, u32, usize)>>,
}

impl<'a> Locations<'a> {
    pub fn new(objects: &'a [CoffObject<'a>], spelling: Spelling) -> Self {
        Self { objects, spelling, lines: Default::default() }
    }

    fn lines(&self, object: usize) -> std::rc::Rc<Lines<'a>> {
        self.lines.borrow_mut().entry(object).or_default().clone()
    }

    /// `FILE:LINE` of a place, if the object's debug information has it.
    fn source(&self, object: usize, site: Site) -> Option<String> {
        let lines = self.lines(object);
        let object = &self.objects[object];
        let codeview = lines.codeview.get_or_init(|| codeview::Lines::read(object));
        codeview.find(site).map(|(file, line)| format!("{}:{line}", String::from_utf8_lossy(file))).or_else(|| {
            let found = lines.dwarf.get_or_init(|| dwarf(object)).find(site.section, u64::from(site.offset))?;
            (found.line != 0).then(|| format!("{}:{}", found.gnu, found.line))
        })
    }

    /// The function or variable around a place, or its section and offset.
    pub fn enclosing(&self, object: usize, site: Site) -> String {
        let lines = self.lines(object);
        let object = &self.objects[object];
        let named = lines.named.get_or_init(|| named(object));
        let after = named.partition_point(|&(section, offset, _)| (section, offset) <= (site.section, site.offset));
        match after.checked_sub(1).map(|at| named[at]) {
            Some((section, _, symbol)) if section == site.section => {
                self.spelling.name(object.symbol_name(&object.symbols.at(symbol))).into_owned()
            }
            _ => {
                let section = object.section_name_at(site.section);
                format!("{}+{:#x}", String::from_utf8_lossy(section), site.offset)
            }
        }
    }

    /// `OBJECT:(FUNCTION)` for a message about a place.
    pub fn place(&self, object: usize, site: Site) -> String {
        format!("{}:({})", self.objects[object].name, self.enclosing(object, site))
    }

    /// What a message about the relocation at a place starts with: the source
    /// line if known, the object and function, and the symbol it names.
    pub fn relocation(&self, object: usize, site: Site, symbol: &[u8]) -> String {
        let source = self.source(object, site).map_or_else(String::new, |source| format!("{source}: "));
        format!("{source}{}: relocation against `{}`", self.place(object, site), self.spelling.name(symbol))
    }

    /// lld's `>>> referenced by` lines, each after a line break. A name with
    /// no use in a section is only in the symbol table of `named_by`.
    pub fn referenced_by(&self, references: &References, named_by: &str) -> String {
        if references.sites.is_empty() {
            return format!("\n>>> referenced by {named_by}");
        }
        let mut text = String::new();
        for &(object, site) in &references.sites {
            text.push_str("\n>>> referenced by ");
            if let Some(source) = self.source(object, site) {
                let _ = write!(text, "{source}\n>>>               ");
            }
            text.push_str(&self.place(object, site));
        }
        if references.count > references.sites.len() {
            let _ = write!(text, "\n>>> referenced {} more times", references.count - references.sites.len());
        }
        text
    }

    /// Whether and where two definitions of `name` clash: each as an object
    /// and the place in it, if the definition has one.
    pub fn duplicate(&self, name: &[u8], definitions: [(usize, Option<Site>); 2]) -> String {
        let mut text = format!("duplicate symbol `{}`", self.spelling.name(name));
        for (object, site) in definitions {
            text.push_str("\n>>> defined at ");
            if let Some(source) = site.and_then(|site| self.source(object, site)) {
                let _ = write!(text, "{source}\n>>>            ");
            }
            text.push_str(&self.objects[object].name);
        }
        text
    }
}

/// The functions and variables of an object as (section, offset, symbol),
/// sorted; the first symbol of each place.
fn named(object: &CoffObject<'_>) -> Vec<(usize, u32, usize)> {
    let mut named: Vec<_> = (object.symbols.iter().enumerate())
        // A static symbol with auxiliary records and no value is the section's own.
        .filter(|(_, symbol)| {
            symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                || symbol.storage_class == IMAGE_SYM_CLASS_STATIC && !(symbol.value == 0 && symbol.aux_count != 0)
        })
        .filter_map(|(index, symbol)| definition(&symbol).map(|at| (at.section, at.offset, index)))
        .collect();
    named.sort_unstable();
    named.dedup_by_key(|&mut (section, offset, _)| (section, offset));
    named
}

/// One failure from a link's messages of one kind, at most `limit` of them (0
/// for no limit) and then a note naming the option, as lld-link stops.
pub fn failure(messages: Vec<String>, limit: (usize, bool)) -> anyhow::Error {
    bald_error::resolution(limited(messages, limit))
}

/// The text of [`failure`].
#[cold]
pub fn limited(mut messages: Vec<String>, (limit, mingw_spelling): (usize, bool)) -> String {
    if limit != 0 && messages.len() > limit {
        messages.truncate(limit);
        let option = if mingw_spelling { "--error-limit=0" } else { "/errorlimit:0" };
        messages.push(format!("too many errors emitted, stopping now (use {option} to see all errors)"));
    }
    messages.join("\n\n")
}

/// The object's DWARF line table, its relocations applied.
fn dwarf(object: &CoffObject<'_>) -> LineTable {
    let is_debug = |section: usize| object.section_name_at(section).starts_with(b".debug_");
    let bases = SectionBases::new((object.sections.iter().enumerate()).map(|(index, section)| {
        if is_debug(index) { 0 } else { u64::from(section.size_of_raw_data.max(section.virtual_size)) }
    }));
    let data = SECTIONS.map(|name| {
        let index = (0..object.sections.len()).find(|&index| object.section_name_at(index) == name);
        index.and_then(|index| relocated(object, index, &bases, is_debug)).unwrap_or_default()
    });
    LineTable::read(data, false, bases)
}

/// Section `index`'s bytes with its address and debug-section offset
/// relocations applied, as [`SectionBases`] places the sections. `None` for a
/// damaged object, whose report goes without a source line.
fn relocated(
    object: &CoffObject<'_>,
    index: usize,
    bases: &SectionBases,
    is_debug: impl Fn(usize) -> bool,
) -> Option<Vec<u8>> {
    let mut bytes = object.section_data(&object.sections[index]).to_vec();
    for reloc in object.relocs(index) {
        let width = match (object.header.machine, reloc.rtype) {
            (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR64) | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR64) => {
                8
            }
            (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32 | IMAGE_REL_AMD64_SECREL)
            | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32 | IMAGE_REL_ARM64_SECREL)
            | (IMAGE_FILE_MACHINE_I386, IMAGE_REL_I386_DIR32 | IMAGE_REL_I386_SECREL) => 4,
            _ => continue,
        };
        let at = reloc.virtual_address as usize;
        let field = bytes.get_mut(at..at.checked_add(width)?)?;
        let mut value = [0; 8];
        value[..width].copy_from_slice(field);
        let mut value = u64::from_le_bytes(value);
        if let Some(target) = definition(&object.symbols.get(reloc.symbol.index())?) {
            value = value.wrapping_add(u64::from(target.offset));
            if !is_debug(target.section) {
                value = value.wrapping_add(bases.base(target.section)?);
            }
        }
        field.copy_from_slice(&value.to_le_bytes()[..width]);
    }
    Some(bytes)
}
