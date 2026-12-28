use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use bald_script_env::{BaseEnv, SectionRef};
use rustc_hash::{FxHashMap, FxHashSet};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Value {
    pub value: u64,
    pub out: Option<OutputSectionId>,
}
pub struct Environment<'a, 'p> {
    pub defined: &'a FxHashSet<Vec<u8>>,
    pub dot: u64,
    pub current: Option<OutputSectionId>,
    pub base: u64,
    pub headers: u64,
    pub prepared: &'a Prepared<'p>,
    pub symbols: &'a Symbols<'p>,
    pub imports: &'a ImportAddresses,
    pub values: &'a FxHashMap<Vec<u8>, Value>,
    /// The script, for its location symbols (GNU ld PR 32867).
    pub script: &'a bald_script_sections::Sections,
}
impl<'a> Environment<'a, '_> {
    /// `--defsym q=data` resolves with the image's other aliases, after the
    /// script's symbols. Until then `q` reads as `data`.
    fn target<'n>(&self, mut name: &'n [u8]) -> &'n [u8]
    where
        'a: 'n,
    {
        for _ in 0..self.prepared.symbols.alternate_by_source.len() {
            if self.values.contains_key(name)
                || self.symbols.absolutes.contains_key(name)
                || self.symbols.definitions.contains_key(name)
            {
                break;
            }
            let Some(&next) = self.prepared.symbols.alternate_by_source.get(name) else { break };
            name = next;
        }
        name
    }
    /// The address of an imported function's thunk or of an `__imp_` pointer.
    fn import(&self, name: &[u8]) -> Option<u64> {
        let slot = name.strip_prefix(b"__imp_").and_then(|import| self.imports.slots.get(import));
        slot.or_else(|| self.imports.thunks.get(name)).copied()
    }
}
impl BaseEnv for Environment<'_, '_> {
    fn defined(&self, name: &[u8]) -> bool {
        self.defined.contains(name)
            || self.import(name).is_some()
            || matches!(name, b"__image_base__" | b"__ImageBase" | b"__section_alignment__" | b"__file_alignment__")
    }
    fn dot(&self) -> u64 {
        self.dot
    }
    fn dot_section(&self) -> Option<SectionRef> {
        self.current.map(|id| SectionRef::Output(id.index() as u32))
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        let name = self.target(name);
        self.values
            .get(name)
            .map(|v| v.value)
            .or_else(|| {
                self.symbols
                    .absolutes
                    .get(name)
                    .copied()
                    .or_else(|| self.symbols.definitions.get(name).map(|d| self.base + d.rva))
                    .or_else(|| self.import(name).map(|rva| self.base + rva))
            })
            .or(match name {
                b"__image_base__" | b"__ImageBase" => Some(self.base),
                b"__section_alignment__" => Some(self.prepared.sect_align),
                b"__file_alignment__" => Some(self.prepared.file_align),
                _ => None,
            })
    }
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        let name = self.target(name);
        self.values
            .get(name)
            .and_then(|v| v.out)
            .or_else(|| self.symbols.definitions.get(name).map(|d| d.out))
            .or_else(|| {
                let (rva, outsecs) = (self.import(name)?, &self.prepared.outsecs);
                self.prepared.order.iter().copied().find(|id| {
                    let section = &outsecs[id.index()];
                    (section.rva..section.rva + section.size).contains(&rva)
                })
            })
            .map(|id| SectionRef::Output(id.index() as u32))
    }
    /// A location symbol with no section reads as an address inside a
    /// section, not as GNU ld's number (PR 32867).
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        self.symbol_section(name).is_none() && bald_script_locations::is_location(self.script, name)
    }
    fn section(&self, name: &[u8]) -> Option<(u64, u64)> {
        let &id = self.prepared.out_index.get(name)?;
        let s = &self.prepared.outsecs[id.index()];
        Some((self.base + s.rva, s.size))
    }
    fn section_ref(&self, id: &SectionRef) -> Option<(u64, u64)> {
        match id {
            SectionRef::Output(i) => {
                let s = self.prepared.outsecs.get(*i as usize)?;
                Some((self.base + s.rva, s.size))
            }
            SectionRef::Name(n) => self.section(n.as_bytes()),
            SectionRef::Undefined => Some((0, 0)),
        }
    }
    fn section_align(&self, name: &[u8]) -> Option<u64> {
        self.prepared.out_index.get(name).map(|id| self.prepared.outsecs[id.index()].align)
    }
    fn headers_size(&self) -> u64 {
        self.headers
    }
    fn max_page_size(&self) -> u64 {
        0x1000
    }
    fn common_page_size(&self) -> u64 {
        0x1000
    }
}
