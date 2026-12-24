mod gnu;
use anyhow::{Context, Result, bail};
use bald_binary_read::FixedRecord;
use bald_coff_directive_option::DirectiveOption;
use bald_coff_types::{
    CodeViewTypeSections, FileHeader, IMAGE_FILE_MACHINE_UNKNOWN, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_LNK_INFO,
    IMAGE_SCN_LNK_REMOVE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_SECTION, IMAGE_SYM_CLASS_WEAK_EXTERNAL,
    ObjectHeader, Reloc, RelocationTable, RelocationTableError, SYMBOL_SIZE, SectionHeader, Symbol, SymbolId,
    SymbolRecord,
};
use bald_error::{ResultExt as _, implementation::integer_context as int_context};
use bald_error_core::ErrorKind;
use std::collections::HashMap;
use std::ops::Range;
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
enum SymbolFormat {
    Regular = SYMBOL_SIZE,
    BigObj = 20,
}
#[derive(Clone)]
pub struct CoffObject<'a> {
    pub name: String,
    pub origin: bald_input_origin::Origin,
    pub data: &'a [u8],
    pub header: ObjectHeader,
    pub sections: SectionHeaders<'a>,
    /// COMDAT choices already resolved against LTO selection objects.
    pub selected_comdats: Vec<Option<bool>>,
    /// /FUNCTIONPADMIN bytes before a hot-patchable code section.
    pub hotpatch_padding: u32,
    /// LLVM codegen definitions participate in LLD's auto-export policy even
    /// when COFF represents a source weak definition as a fallback alias.
    pub lto_generated: bool,
    /// A directive-only view of a selected LLVM IR input: the names it defines.
    pub lto_summary: Option<Box<[&'a [u8]]>>,
    pub symbols: Symbols,
    symbol_records: &'a [u8],
    symbol_format: SymbolFormat,
    defined_external_count: usize,
    string_table_off: usize,
    long_section_names: Vec<(u32, SectionName)>, // by section: those whose header's name starts with `/`
    droppable_sections: Vec<u8>,
    gnu_lto_sections: bool,
    addrsig_sections: Vec<u32>,
    zero_backed: Vec<u32>,
    info_sections: Vec<u32>,
    codeview_sections: Vec<u32>,
    guard_sections: Vec<u32>,
    directives: Vec<Directive<'a>>,
    directive_start: usize,
    directive_options: u32, // DirectiveOption::mask_of the directives from directive_start
    raw_directives: RawSectionsCache<'a>,
    /// Each symbol's name ID in a link's name table, which `set_name_ids`
    /// names: `u32::MAX` where the table has none.
    name_ids: bald_par::Once<(u64, Box<[u32]>)>,
    /// `marker_references`, once asked.
    markers: bald_par::Once<bool>,
    section_families: SectionFamilies,
    /// Directives `retain_gnu_directives` set aside, kept for GNU's warnings.
    non_gnu_directives: Vec<Directive<'a>>,
    /// `has_non_gnu_directives`, once asked.
    non_gnu: bald_par::Once<bool>,
}
use bald_coff_directive_sources::SourceDirective as Directive;
use bald_coff_index::raw_sections::RawSectionsCache;
use bald_coff_index::section_headers::SectionHeaders;
use bald_coff_index::{Indexer, SectionFamilies, SymbolIndex, inline_name, symbols::Symbols};
#[derive(Clone, Copy)]
struct SectionName {
    start: usize,
    end: usize,
}
use bald_coff_types::sections::long_name_offset;
impl<'a> CoffObject<'a> {
    pub fn parse(name: impl Into<String>, data: &'a [u8]) -> bald_error_core::Result<CoffObject<'a>> {
        ParsedHeaders::read(name.into(), data)
            .and_then(|mut headers| {
                let decoded = headers.decode_symbols()?;
                headers.finish(decoded)
            })
            .with_kind(ErrorKind::InvalidInput)
    }
    /// [`Self::parse`] without decoding the symbol table: its headers,
    /// sections, relocation tables and directives, and no `symbols`. For an
    /// archive member whose symbols are known from elsewhere: decoding every
    /// symbol of a Debug object is most of parsing it.
    pub fn parse_light(name: impl Into<String>, data: &'a [u8]) -> bald_error_core::Result<CoffObject<'a>> {
        ParsedHeaders::read(name.into(), data)
            .and_then(|headers| headers.finish(Default::default()))
            .with_kind(ErrorKind::InvalidInput)
    }
    /// [`Self::parse_light`] of an archive member whose selection facts were
    /// recorded when a link parsed it in full, from its archive of the same
    /// identity: its header and its one `.drectve` section, `(section index,
    /// file offset, size)` as recorded, if any. No section headers are read;
    /// the object has no sections until it is parsed again in full.
    pub fn parse_replayed(
        name: impl Into<String>,
        data: &'a [u8],
        drectve: Option<(u32, u32, u32)>,
    ) -> bald_error_core::Result<CoffObject<'a>> {
        let name = name.into();
        let replayed = || -> Result<CoffObject<'a>> {
            let (header, symbol_format) = object_header(&name, data)?;
            let mut directives = Vec::new();
            let mut raw_directives = RawSectionsCache::default();
            if let Some((index, at, size)) = drectve {
                let raw = if size == 0 {
                    &[][..]
                } else {
                    bald_binary_read::slice(data, at as usize, size as usize)
                        .with_context(|| format!("{name}: recorded directives are outside the object"))?
                };
                raw_directives.push(raw);
                bald_coff_directive_sources::append_section(raw, index, &mut directives);
            }
            Ok(CoffObject {
                origin: Default::default(),
                name: name.clone(),
                data,
                header,
                sections: SectionHeaders::default(),
                symbols: Symbols::default(),
                selected_comdats: Vec::new(),
                hotpatch_padding: 0,
                lto_generated: false,
                lto_summary: None,
                symbol_records: &[],
                symbol_format,
                defined_external_count: 0,
                string_table_off: 0,
                long_section_names: Vec::new(),
                droppable_sections: Vec::new(),
                gnu_lto_sections: false,
                addrsig_sections: Vec::new(),
                zero_backed: Vec::new(),
                info_sections: Vec::new(),
                codeview_sections: Vec::new(),
                guard_sections: Vec::new(),
                directive_options: DirectiveOption::mask_of(directives.iter().map(|d| d.name())),
                directives,
                directive_start: 0,
                raw_directives,
                name_ids: Default::default(),
                markers: Default::default(),
                section_families: Default::default(),
                non_gnu_directives: Vec::new(),
                non_gnu: Default::default(),
            })
        };
        replayed().with_kind(ErrorKind::InvalidInput)
    }
    /// Whether [`Self::parse_light`] made this object: it has symbols it did not decode.
    pub fn is_light(&self) -> bool {
        self.symbols.is_empty() && self.header.number_of_symbols != 0
    }
}
/// Validated ranges shared by full parsing and the directive-only path.
struct ParsedHeaders<'a> {
    name: String,
    data: &'a [u8],
    header: ObjectHeader,
    sections: SectionHeaders<'a>,
    symbol_records: &'a [u8],
    symbol_format: SymbolFormat,
    strings: StringTable<'a>,
}
impl<'a> ParsedHeaders<'a> {
    fn read(name: String, data: &'a [u8]) -> Result<Self> {
        let (header, sec_off, symbol_format) = object_header_at(&name, data)?;
        // Section headers follow the (optional-header-less for objects) file
        // header immediately.
        let nsec = header.number_of_sections as usize;
        let Some(section_headers_end) =
            bald_binary_read::array_end(data, sec_off, nsec, std::mem::size_of::<SectionHeader>())
        else {
            bail!("{name}: {} section headers at {sec_off:#x} exceed the {:#x}-byte object", nsec, data.len());
        };
        let sections =
            SectionHeaders::read(data, sec_off, nsec).with_context(|| format!("{name}: truncated section headers"))?;
        for (i, sh) in sections.iter().enumerate() {
            // A zero raw pointer denotes virtual zero-filled storage even
            // when the input carries initialized-data characteristics.
            if sh.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                && sh.size_of_raw_data != 0
                && sh.pointer_to_raw_data != 0
                && bald_binary_read::range_end(data, sh.pointer_to_raw_data as usize, sh.size_of_raw_data as usize)
                    .is_none()
            {
                bail!(
                    "{name}: section {i} claims {} bytes of raw data at {:#x}, past the {:#x}-byte object",
                    { sh.size_of_raw_data },
                    { sh.pointer_to_raw_data },
                    data.len()
                );
            }
            // Checked here, read again by `relocs`: 24 bytes for each of a
            // link's sections cost more to keep than to work out.
            match RelocationTable::parse(data, sh) {
                Ok(_) => {}
                Err(RelocationTableError::MissingPointer) => {
                    bail!(
                        "{name}: section {i} has {} relocations but no relocation-table pointer",
                        sh.number_of_relocations
                    );
                }
                Err(RelocationTableError::InvalidExtendedSentinel(actual)) => {
                    bail!(
                        "{name}: section {i} sets IMAGE_SCN_LNK_NRELOC_OVFL but its relocation count is {actual:#x}, not 0xffff"
                    );
                }
                Err(RelocationTableError::TruncatedExtendedCount) => {
                    bail!("{name}: section {i} has a truncated extended relocation count");
                }
                Err(RelocationTableError::ExtendedCountTooSmall(count)) => {
                    bail!(
                        "{name}: section {i} extended relocation count {count:#x} represents fewer than 0xffff relocations"
                    );
                }
                Err(RelocationTableError::OutOfBounds) => {
                    bail!(
                        "{name}: section {i} relocation table extends past the end of the {:#x}-byte object",
                        data.len()
                    );
                }
            }
        }
        // Symbol table + the string table immediately after it.
        let symtab = header.pointer_to_symbol_table as usize;
        let nsym = header.number_of_symbols as usize;
        if nsym != 0 && (symtab == 0 || symtab < section_headers_end) {
            bail!("{name}: invalid COFF symbol-table offset {symtab:#x}");
        }
        let Some(symbol_end) = bald_binary_read::array_end(data, symtab, nsym, symbol_format as usize) else {
            bail!("{name}: symbol table is out of bounds in the {:#x}-byte object", data.len());
        };
        let symbol_records = &data[symtab..symbol_end];
        let string_table_off = symbol_end;
        let has_long_section_name = sections.iter().any(|section| section.name[0] == b'/');
        // The string table follows the symbol table: without one, offset 0
        // would read the file header as names.
        if has_long_section_name && symtab == 0 {
            bail!("{name}: long section name without a COFF symbol and string table");
        }
        let string_table_end = if nsym != 0 || symtab != 0 || has_long_section_name {
            let size = bald_binary_read::read_u32_le(data, string_table_off)
                .with_context(|| format!("{name}: missing COFF string-table header"))? as usize;
            // cvtres emits zero for an empty string table. Long-name offsets
            // are still validated against the resulting empty range below.
            if size != 0 && size < 4 {
                bail!("{name}: invalid COFF string-table size {size}");
            }
            let Some(end) = bald_binary_read::range_end(data, string_table_off, size) else {
                bail!("{name}: string table is out of bounds in the {:#x}-byte object", data.len());
            };
            end
        } else {
            string_table_off
        };
        let strings = StringTable::new(string_table_off, &data[string_table_off..string_table_end]);
        Ok(Self { name, data, header, sections, symbol_records, symbol_format, strings })
    }
    fn decode_symbols(&mut self) -> Result<(Symbols, usize)> {
        let Self { ref name, ref header, symbol_records, symbol_format, strings, .. } = *self;
        let nsec = self.sections.len();
        let nsym = header.number_of_symbols as usize;
        let bigobj = symbol_format == SymbolFormat::BigObj;
        let mut symbols = vec![Symbol::placeholder(); nsym];
        let mut defined_external_count = 0usize;
        let mut index = Indexer::default();
        let mut i = 0;
        while i < nsym {
            let mut sym = if bigobj {
                let r = FixedRecord::<20>::at(symbol_records, i * symbol_format as usize)
                    .context("truncated bigobj symbol")?;
                let mut name_raw = [0; 8];
                name_raw.copy_from_slice(&r.bytes()[..8]);
                Symbol {
                    name_raw,
                    name_len: 0,
                    value: r.u32_le::<8>(),
                    section_number: r.u32_le::<12>() as i32,
                    sym_type: r.u16_le::<16>(),
                    storage_class: r.u8::<18>(),
                    aux_count: r.u8::<19>(),
                }
            } else {
                SymbolRecord(
                    FixedRecord::<SYMBOL_SIZE>::at(symbol_records, i * symbol_format as usize)
                        .context("truncated COFF symbol")?,
                )
                .decode()
            };
            let naux = sym.aux_count as usize;
            if sym.section_number > 0 && sym.section_number as usize > nsec {
                bail!("{name}: symbol {i} names section {} but the object has {nsec}", sym.section_number);
            }
            let next = i.checked_add(1 + naux).context("COFF auxiliary-symbol count overflow")?;
            if next > nsym {
                bail!(
                    "{name}: symbol {i} has {naux} auxiliary records but only {} symbol-table slots remain",
                    nsym - i - 1
                );
            }
            if let Some(offset) = sym.long_name_offset() {
                sym.name_len = u32::try_from(strings.name(name, offset, "symbol", i)?.len())
                    .map_err(|e| int_context(e, "COFF symbol name exceeds u32"))?;
            } else {
                sym.name_len = sym.name_raw.iter().position(|&byte| byte == 0).unwrap_or(8) as u32;
            }
            if sym.storage_class == IMAGE_SYM_CLASS_EXTERNAL && sym.section_number > 0 {
                defined_external_count += 1;
            }
            if sym.storage_class == IMAGE_SYM_CLASS_SECTION && sym.section_number == 0 {
                declare_section(&mut self.sections, &mut sym, strings.bytes)?;
            }
            index.note(i as u32, &sym);
            symbols[i] = sym;
            // The array was initialized with empty placeholders, so auxiliary
            // slots already line up with their raw symbol-table indices.
            i = next;
        }
        Ok((Symbols::indexed(symbols, index.finish()), defined_external_count))
    }
    fn finish(self, (symbols, defined_external_count): (Symbols, usize)) -> Result<CoffObject<'a>> {
        let Self { name, data, header, sections, symbol_records, symbol_format, strings } = self;
        let mut long_section_names = Vec::new();
        let mut droppable_sections = Vec::with_capacity(sections.len());
        let mut gnu_lto_sections = false;
        let mut addrsig_sections = Vec::new();
        let mut zero_backed = Vec::new();
        let mut info_sections = Vec::new();
        let mut codeview_sections = Vec::new();
        let mut guard_sections = Vec::new();
        let mut section_families = SectionFamilies::default();
        let mut directives = Vec::new();
        let mut directive_start = 0;
        let mut raw_directives = RawSectionsCache::default();
        for (i, section) in sections.iter().enumerate() {
            let section_name = if section.name[0] != b'/' {
                inline_name(&section.name)
            } else {
                let digits = &section.name[1..];
                let end = digits.iter().position(|&byte| byte == 0).unwrap_or(digits.len());
                let text = std::str::from_utf8(&digits[..end])
                    .with_context(|| format!("{name}: section {i} has a non-ASCII long-name offset"))?;
                let offset = long_name_offset(text)
                    .with_context(|| format!("{name}: section {i} has invalid long-name offset `{text}`"))?;
                let string = strings.name(&name, offset, "section", i)?;
                let start = strings.start + offset;
                long_section_names.push((i as u32, SectionName { start, end: start + string.len() }));
                string
            };
            if section_name == b".drectve" {
                let raw = section_bytes(data, section);
                raw_directives.push(raw);
                // LLVM retains only the last directive section. GNU's raw
                // directive grammar still reads the complete source stream.
                directive_start = directives.len();
                bald_coff_directive_sources::append_section(raw, i as u32, &mut directives);
            }
            droppable_sections.push(if section_is_droppable(section, section_name) {
                // DWARF, which an image keeps only when asked (`keep_dwarf`).
                1 + u8::from(
                    bald_coff_types::section_family::is_dwarf(section_name)
                        && section.characteristics & IMAGE_SCN_LNK_REMOVE == 0,
                )
            } else {
                0
            });
            let families = SectionFamilies::of_section(section_name, section, section_bytes(data, section));
            if section.characteristics & IMAGE_SCN_LNK_INFO != 0 {
                info_sections.push(i as u32);
            }
            if families.contains(SectionFamilies::ZERO_BACKED) {
                zero_backed.push(i as u32);
            }
            section_families.insert(families);
            gnu_lto_sections |= section_name.starts_with(b".gnu.lto_");
            if section_name.starts_with(b".debug$") {
                codeview_sections.push(i as u32);
            } else if is_guard_table(section_name) {
                guard_sections.push(i as u32);
            }
            if section_name == b".llvm_addrsig" {
                addrsig_sections.push(i as u32);
            }
        }
        Ok(CoffObject {
            origin: Default::default(),
            name,
            data,
            header,
            sections,
            symbols,
            selected_comdats: Vec::new(),
            hotpatch_padding: 0,
            lto_generated: false,
            lto_summary: None,
            symbol_records,
            symbol_format,
            defined_external_count,
            string_table_off: strings.start,
            long_section_names,
            droppable_sections,
            gnu_lto_sections,
            addrsig_sections,
            zero_backed,
            info_sections,
            codeview_sections,
            guard_sections,
            directive_options: DirectiveOption::mask_of(directives[directive_start..].iter().map(|d| d.name())),
            directives,
            directive_start,
            raw_directives,
            name_ids: Default::default(),
            markers: Default::default(),
            section_families,
            non_gnu_directives: Vec::new(),
            non_gnu: Default::default(),
        })
    }
}
fn is_guard_table(name: &[u8]) -> bool {
    matches!(name, b".gfids$y" | b".giats$y" | b".gljmp$y" | b".gehcont$y" | b".sxdata")
}
#[cold]
fn declare_section(sections: &mut SectionHeaders<'_>, symbol: &mut Symbol, strings: &[u8]) -> Result<()> {
    let name = symbol.long_name_offset().map_or(&symbol.name_raw[..], |offset| &strings[offset..]);
    sections.push(SectionHeader::empty_declaration(&name[..symbol.name_len as usize], symbol.value));
    symbol.section_number = i32::try_from(sections.len())?;
    symbol.value = 0;
    Ok(())
}
impl<'a> CoffObject<'a> {
    /// Resolve inline or string-table names, borrowed from sym or mapped input.
    /// Whether an external symbol's name contains `BYTE`. One search of the
    /// string table and what follows it rules out every long name at once.
    pub fn external_name_contains<const BYTE: u8>(&self) -> bool {
        let long = memchr::memchr(BYTE, self.data.get(self.string_table_off..).unwrap_or_default()).is_some();
        self.symbols.iter().any(|symbol| {
            symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && (long || symbol.long_name_offset().is_none())
                && self.symbol_name(symbol).contains(&BYTE)
        })
    }
    /// Whether a symbol with no section is named `etext`, `_etext`, or
    /// starts `__start_`/`__stop_` (or `___start_`/`___stop_`): the GNU
    /// markers a link may define. Remembered, as symbol names never change.
    pub fn marker_references(&self) -> bool {
        *self.markers.get_or_init(|| {
            self.symbols.iter().filter(|symbol| symbol.section_number == 0).any(|symbol| {
                let name = self.symbol_name(symbol);
                let name = name.strip_prefix(b"_").filter(|rest| rest.starts_with(b"__")).unwrap_or(name);
                matches!(name, b"etext" | b"_etext") || name.starts_with(b"__start_") || name.starts_with(b"__stop_")
            })
        })
    }
    /// Record each symbol's ID in name table `table`, once.
    pub fn set_name_ids(&self, table: u64, ids: Box<[u32]>) {
        let _ = self.name_ids.set((table, ids));
    }
    /// Each symbol's ID in name table `table`, if recorded for it.
    pub fn name_ids(&self, table: u64) -> Option<&[u32]> {
        self.name_ids.get().filter(|(recorded, _)| *recorded == table).map(|(_, ids)| &ids[..])
    }
    pub fn symbol_name<'s>(&'s self, sym: &'s Symbol) -> &'s [u8] {
        let raw = &sym.name_raw;
        if let Some(off) = sym.long_name_offset() {
            &self.data[self.string_table_off + off..self.string_table_off + off + sym.name_len as usize]
        } else {
            &raw[..sym.name_len as usize]
        }
    }
    /// Borrow names directly from validated input, surviving decoded metadata.
    pub fn symbol_name_at(&self, index: SymbolId) -> &'a [u8] {
        let sym = &self.symbols[index.index()];
        let at = if let Some(off) = sym.long_name_offset() {
            self.string_table_off + off
        } else {
            self.header.pointer_to_symbol_table as usize + index.index() * self.symbol_format as usize
        };
        &self.data[at..at + sym.name_len as usize]
    }
    /// A weak external's auxiliary target, used when no strong definition exists.
    pub fn weak_fallback_index(&self, index: SymbolId) -> Option<SymbolId> {
        let sym = self.symbols.get(index.index())?;
        if sym.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return None;
        }
        let aux = self.first_aux_record(index.index())?;
        Some(SymbolId::from_u32(u32::from_le_bytes([aux[0], aux[1], aux[2], aux[3]])))
    }
    #[inline(always)]
    pub fn weak_external(&self, index: SymbolId) -> Option<(SymbolId, u32)> {
        let sym = self.symbols.get(index.index())?;
        if sym.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return None;
        }
        let aux = self.first_aux_record(index.index())?;
        Some((
            SymbolId::from_u32(u32::from_le_bytes([aux[0], aux[1], aux[2], aux[3]])),
            u32::from_le_bytes([aux[4], aux[5], aux[6], aux[7]]),
        ))
    }
    #[inline]
    pub fn weak_search(&self, index: SymbolId) -> Option<u32> {
        self.weak_external(index).map(|(_, search)| search)
    }
    pub fn first_aux_record(&self, index: usize) -> Option<&[u8]> {
        let symbol = self.symbols.get(index)?;
        if symbol.aux_count == 0 {
            return None;
        }
        let start = index.checked_add(1)?.checked_mul(self.symbol_format as usize)?;
        self.symbol_records.get(start..start.checked_add(self.symbol_format as usize)?)
    }
    /// Concrete codegen fallback used to classify an LTO weak auto-export.
    /// An alias of another external is not a source weak definition.
    pub fn lto_weak_definition(&self, index: usize) -> Option<Symbol> {
        let weak = self.symbols.get(index)?;
        if !self.lto_generated || weak.storage_class != IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return None;
        }
        let (target, _) = self.weak_external(SymbolId::from_usize_unchecked(index))?;
        let target = self.symbols[target.index()];
        let suffix = self.symbol_name(&target).strip_prefix(b".weak.")?.strip_prefix(self.symbol_name(weak))?;
        (target.section_number > 0 && (suffix == b".default" || suffix.starts_with(b".default."))).then_some(target)
    }
    pub fn symbol_index(&self) -> &SymbolIndex {
        self.symbols.index()
    }
    /// The external symbols and their indices, in order; `named_symbols` has the weak externals too.
    pub fn externals(&self) -> impl Iterator<Item = (usize, &Symbol)> + Clone {
        self.symbol_index().externals.iter().map(|&index| (index as usize, &self.symbols[index as usize]))
    }
    pub fn named_symbols(&self) -> impl Iterator<Item = (usize, &Symbol)> + Clone {
        self.symbol_index().named().map(|index| (index as usize, &self.symbols[index as usize]))
    }
    pub fn has_sections(&self, family: SectionFamilies) -> bool {
        self.section_families.contains(family)
    }
    pub fn defined_external_count(&self) -> usize {
        self.defined_external_count
    }
    /// Section names use inline bytes or decimal/base64 string-table offsets.
    pub fn section_name<'s>(&'s self, sh: &'s SectionHeader) -> &'s [u8] {
        if sh.name[0] == b'/' {
            // "/<decimal offset>" into the string table (long section names).
            let s = &sh.name[1..];
            let end = memchr::memchr(0, s).unwrap_or(s.len());
            if let Ok(txt) = std::str::from_utf8(&s[..end])
                && let Some(off) = long_name_offset(txt)
            {
                return self.string_at(self.string_table_off + off);
            }
        }
        let end = sh.name.iter().position(|&c| c == 0).unwrap_or(8);
        &sh.name[..end]
    }
    /// Whether any section is named `.gnu.lto_*`, GCC's LTO GIMPLE.
    /// The sections with a size but no bytes in the file.
    pub fn zero_backed(&self) -> impl Iterator<Item = usize> + '_ {
        self.zero_backed.iter().map(|&at| at as usize)
    }
    /// The `.llvm_addrsig` sections, which list symbols whose addresses matter.
    pub fn addrsig_sections(&self) -> impl ExactSizeIterator<Item = &SectionHeader> {
        self.addrsig_sections.iter().map(|&at| &self.sections[at as usize])
    }
    pub fn has_gnu_lto_sections(&self) -> bool {
        self.gnu_lto_sections
    }
    /// A section's name: in its header, or from where parsing found it.
    #[inline]
    pub fn section_name_at(&self, index: usize) -> &[u8] {
        let name = &self.sections[index].name;
        if name[0] != b'/' { inline_name(name) } else { self.long_section_name(index) }
    }
    fn long_section_name(&self, index: usize) -> &[u8] {
        // Only short names can put a long one before its section's index.
        let names = &self.long_section_names[..self.long_section_names.len().min(index + 1)];
        let near = &names[index.saturating_sub(self.sections.len() - self.long_section_names.len())..];
        let at = near.binary_search_by_key(&(index as u32), |&(section, _)| section);
        let name = near[at.expect("parsing noted every long name")].1;
        &self.data[name.start..name.end]
    }
    #[inline]
    pub fn is_droppable_section(&self, index: usize) -> bool {
        self.droppable_sections[index] != 0
    }
    /// Keep this object's DWARF `.debug_*` sections in the image, as GNU ld
    /// does. They stay droppable to COMDAT selection, GC and ICF, so debug
    /// information keeps nothing else alive.
    pub fn keep_dwarf(&mut self) {
        for code in &mut self.droppable_sections {
            if *code == 2 {
                *code = 3;
            }
        }
    }
    /// Read DWARF sections from `data`, this object's bytes with their names and
    /// contents appended: each one's index, then where those are.
    pub fn replace_dwarf(&mut self, data: &'a [u8], sections: Vec<(usize, Range<usize>, Range<u32>)>) {
        let records = self.symbol_records.as_ptr().addr() - self.data.as_ptr().addr();
        self.symbol_records = &data[records..records + self.symbol_records.len()];
        self.data = data;
        for (index, name, contents) in sections {
            let name = (index as u32, SectionName { start: name.start, end: name.end });
            match self.long_section_names.binary_search_by_key(&name.0, |&(section, _)| section) {
                Ok(at) => self.long_section_names[at] = name,
                Err(at) => self.long_section_names.insert(at, name),
            }
            self.sections[index].name[0] = b'/';
            self.sections[index].pointer_to_raw_data = contents.start;
            self.sections[index].size_of_raw_data = contents.end - contents.start;
            self.droppable_sections[index] = 2;
        }
    }
    pub fn is_kept_dwarf(&self, index: usize) -> bool {
        self.droppable_sections[index] == 3
    }
    /// Drop the IMAGE_SCN_LNK_INFO sections, as lld-link does.
    pub fn discard_info_sections(&mut self) {
        for &index in &self.info_sections {
            self.droppable_sections[index as usize] = 1;
        }
    }
    pub fn discard_section(&mut self, index: usize) {
        self.droppable_sections[index] = 1;
    }
    fn string_at(&self, off: usize) -> &'a [u8] {
        let s = &self.data[off.min(self.data.len())..];
        let end = memchr::memchr(0, s).unwrap_or(s.len());
        &s[..end]
    }
    pub fn section_data(&self, sh: &SectionHeader) -> &'a [u8] {
        section_bytes(self.data, sh)
    }
    /// The flags of the first CodeView `S_COMPILE3` record in `.debug$S`:
    /// the source language in the low byte, HotPatch at bit 14. `None` when
    /// no compiler or assembler recorded one.
    pub fn compile_flags(&self) -> Option<u32> {
        const DEBUG_S_SYMBOLS: u32 = 0xf1;
        const S_COMPILE3: u16 = 0x113c;
        let u16_at = |bytes: &[u8], at: usize| bytes.get(at..at + 2).map(|b| u16::from_le_bytes([b[0], b[1]]));
        let u32_at =
            |bytes: &[u8], at: usize| bytes.get(at..at + 4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        for (index, section) in self.sections.iter().enumerate() {
            if self.section_name_at(index) != b".debug$S" {
                continue;
            }
            let data = self.section_data(section);
            let mut at = 4;
            while let (Some(kind), Some(len)) = (u32_at(data, at), u32_at(data, at + 4)) {
                let start = at + 8;
                let end = start.saturating_add(len as usize).min(data.len());
                if kind == DEBUG_S_SYMBOLS {
                    let mut record = start;
                    while let (Some(size), Some(record_kind)) = (u16_at(data, record), u16_at(data, record + 2)) {
                        if record + 2 + usize::from(size) > end || size < 2 {
                            break;
                        }
                        if record_kind == S_COMPILE3 {
                            return u32_at(data, record + 4);
                        }
                        record += 2 + usize::from(size);
                    }
                }
                at = (end + 3) & !3;
            }
        }
        None
    }
    /// Whether a C, C++ or Rust compiler says it wrote the object: its code
    /// takes an address with a relocation or a RIP-relative `lea`, and calls
    /// only to call. An assembler (MASM's language, or no record) may read
    /// a return address and compute anything from it.
    pub fn compiled(&self) -> bool {
        // CV_CFL_C, CV_CFL_CXX, CV_CFL_RUST.
        self.compile_flags().is_some_and(|flags| matches!(flags & 0xff, 0x00 | 0x01 | 0x15))
    }
    /// Select one CodeView type source for full links, cache probes and relinks.
    pub fn codeview_types(&self) -> Result<&'a [u8]> {
        let mut types = CodeViewTypeSections::default();
        for (index, section) in self.codeview_sections() {
            types.observe(&self.name, self.section_name_at(index), || self.section_data(section))?;
        }
        Ok(types.selected())
    }
    /// The `.debug$` sections and their indices, in order.
    /// The `.gfids$y` tables and their kind, and `.sxdata`, in order.
    pub fn guard_sections(&self) -> impl Iterator<Item = usize> + '_ {
        self.guard_sections.iter().map(|&at| at as usize)
    }
    pub fn codeview_sections(&self) -> impl Iterator<Item = (usize, &SectionHeader)> {
        self.codeview_sections.iter().map(|&at| (at as usize, &self.sections[at as usize]))
    }
    /// COFF linker options in input order, with Windows quoting undone.
    pub fn directives(&self) -> impl ExactSizeIterator<Item = (&[u8], Option<&[u8]>)> + '_ {
        (self.directives[self.directive_start..].iter()).map(|directive| (directive.name(), directive.value()))
    }
    pub fn directive_sources(&self) -> impl Iterator<Item = &Directive<'a>> {
        self.directives.iter()
    }
    pub fn raw_directives(&self) -> impl Iterator<Item = &[u8]> {
        self.raw_directives
            .iter(self.sections.iter().filter(|s| self.section_name(s) == b".drectve").map(|s| self.section_data(s)))
    }
    /// Windows exports remain supported under GNU links; native GNU exports
    /// use their DEF grammar and are processed after archive extraction.
    #[inline(always)]
    pub fn export_directives(&self, gnu: bool) -> impl Iterator<Item = &[u8]> {
        let sources = if gnu { &self.directives[..] } else { &self.directives[self.directive_start..] };
        sources.iter().filter_map(move |directive| {
            let (name, value) = (directive.name(), directive.value());
            (DirectiveOption::Export.is(name) && (!gnu || !directive.gnu_export())).then_some(value).flatten()
        })
    }
    /// [`Self::export_directives`] with the link flavor fixed at compile time.
    pub fn export_directives_in<const GNU: bool>(&self) -> impl Iterator<Item = &[u8]> {
        self.export_directives(GNU)
    }
    /// Values of one MSVC linker option embedded in `.drectve` sections.
    pub fn directive_values(&self, option: DirectiveOption) -> impl Iterator<Item = &[u8]> + '_ {
        self.directive_arguments(option).flatten()
    }
    /// Occurrences of an option, including directives missing a required value.
    pub fn directive_arguments(&self, option: DirectiveOption) -> impl Iterator<Item = Option<&[u8]>> + '_ {
        let start =
            if self.directive_options & option.mask() != 0 { self.directive_start } else { self.directives.len() };
        (self.directives[start..].iter()).filter_map(move |d| option.is(d.name()).then_some(d.value()))
    }
    /// Iterate a section's already-validated relocation records without
    /// allocating or repeating its bounds proof.
    #[inline(always)]
    pub fn relocs(&self, section_index: usize) -> impl ExactSizeIterator<Item = Reloc> + '_ {
        RelocationTable::parse(self.data, &self.sections[section_index]).unwrap_or(RelocationTable::empty()).iter()
    }
}
/// Request a second pass only on reaching a selected /GL object.
#[derive(Debug)]
pub struct MsvcGl;

impl std::fmt::Display for MsvcGl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("MSVC /GL input requires /LTCG")
    }
}

/// An object's file header, where its section headers start, and its
/// symbol record size (bigobj's are 20 bytes).
fn object_header_at(name: &str, data: &[u8]) -> Result<(ObjectHeader, usize, SymbolFormat)> {
    if data.len() < std::mem::size_of::<FileHeader>() {
        bail!("{name}: too small for a COFF header");
    }
    // A crash or a full disk leaves these; they would link as empty objects.
    if data.starts_with(&[0; 20]) {
        bail!("{name}: not a COFF object: its header is all zeros");
    }
    // Archive headers can be unaligned; sec_off includes the optional header.
    let bigobj = bald_coff_archive::is_bigobj(data);
    if !bigobj && data.starts_with(&[0, 0, 0xff, 0xff]) {
        let error = bald_error::unsupported(format!(
            "{name}: not a native COFF object (an MSVC /GL object?); recompile without /GL"
        ));
        return Err(if bald_coff_archive::is_msvc_gl(data) { error.context(MsvcGl) } else { error });
    }
    let (header, sec_off, symbol_format) = if bigobj {
        let h = FixedRecord::<56>::at(data, 0).context("truncated bigobj header")?;
        if h.u16_le::<4>() != 2 {
            bail!("{name}: unsupported bigobj version {}", h.u16_le::<4>());
        }
        (
            ObjectHeader {
                machine: h.u16_le::<6>(),
                number_of_sections: h.u32_le::<44>(),
                time_date_stamp: h.u32_le::<8>(),
                pointer_to_symbol_table: h.u32_le::<48>(),
                number_of_symbols: h.u32_le::<52>(),
                size_of_optional_header: 0,
                characteristics: 0,
            },
            56,
            SymbolFormat::BigObj,
        )
    } else {
        let h: FileHeader =
            bald_binary_read::pod(data, 0).with_context(|| format!("{name}: too small for a COFF header"))?;
        let off =
            20usize.checked_add(h.size_of_optional_header as usize).context("COFF section-header offset overflow")?;
        (ObjectHeader::from(h), off, SymbolFormat::Regular)
    };
    if header.machine != IMAGE_FILE_MACHINE_UNKNOWN && !bald_coff_types::is_object_machine(header.machine) {
        // Another format's archive member: its first bytes are no machine.
        let format = match data[..4] {
            [0x7f, b'E', b'L', b'F'] => Some("ELF"),
            [0xcf, 0xfa, 0xed, 0xfe] => Some("Mach-O"),
            [0, b'a', b's', b'm'] => Some("WebAssembly"),
            [..] => None,
        };
        if let Some(format) = format {
            bail!("{name}: not a COFF object, but {format}");
        }
        return Err(bald_error::unsupported(format!("{name}: unsupported COFF machine {:#06x}", header.machine)));
    }
    Ok((header, sec_off, symbol_format))
}
fn object_header(name: &str, data: &[u8]) -> Result<(ObjectHeader, SymbolFormat)> {
    object_header_at(name, data).map(|(header, _, symbol_format)| (header, symbol_format))
}
/// IMAGE_SCN_LNK_INFO alone keeps a section, as lld-link and GNU ld do.
fn section_is_droppable(section: &SectionHeader, name: &[u8]) -> bool {
    section.characteristics & IMAGE_SCN_LNK_REMOVE != 0
        // `.voltbl` is MSVC's volatile metadata, which link.exe consumes (LLD #44456).
        || is_guard_table(name)
        || name == b".voltbl"
        || name == b".llvm_addrsig"
        || name == b".llvm.call-graph-profile"
        || name == b".debug"
        || bald_coff_types::section_family::is_dwarf(name)
        || bald_coff_types::section_family::is_codeview(name)
        || name == b".drectve"
}

fn section_bytes<'a>(data: &'a [u8], section: &SectionHeader) -> &'a [u8] {
    if section.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 || section.pointer_to_raw_data == 0 {
        return &[];
    }
    bald_binary_read::slice(data, section.pointer_to_raw_data as usize, section.size_of_raw_data as usize)
        .unwrap_or(&[])
}

/// Parse the global `/ALTERNATENAME:from=to` map from live COFF objects.
/// Identical repetitions are harmless (common headers emit them in many
/// translation units), while two different fallbacks for one name are a link
/// error regardless of whether that name is ultimately referenced.
pub fn alternate_names<'a>(objects: impl IntoIterator<Item = &'a CoffObject<'a>>) -> Result<Vec<(&'a [u8], &'a [u8])>> {
    let mut mappings = Vec::new();
    let mut by_source: HashMap<&[u8], &[u8]> = HashMap::new();
    for object in objects {
        for value in object.directive_values(DirectiveOption::AlternateName) {
            let (from, to) = key_value(object, "/ALTERNATENAME", value)?;
            if let Some(&previous) = by_source.get(from) {
                if previous != to {
                    bail!(
                        "conflicting /ALTERNATENAME for `{}`: `{}` and `{}`",
                        String::from_utf8_lossy(from),
                        String::from_utf8_lossy(previous),
                        String::from_utf8_lossy(to)
                    );
                }
                continue;
            }
            by_source.insert(from, to);
            mappings.push((from, to));
        }
    }
    Ok(mappings)
}

/// Enforce `/FAILIFMISMATCH:key=value` directives from the live objects;
/// unextracted archive members' directives do not count.
pub fn validate_fail_if_mismatch(objects: &[CoffObject<'_>]) -> Result<()> {
    let mut required: HashMap<Vec<u8>, (Vec<u8>, String)> = HashMap::new();
    for object in objects {
        for argument in object.directive_values(DirectiveOption::FailIfMismatch) {
            let (key, value) = key_value(object, "/FAILIFMISMATCH", argument)?;
            // Command-line options arrive as the command-line object.
            let name = Some(&*object.name)
                .filter(|n| !bald_coff_types::SyntheticObject::CommandLine.is(n))
                .unwrap_or("cmd-line");
            if let Some((previous, source)) = required.get(key) {
                if previous != value {
                    bail!(
                        "/failifmismatch: mismatch detected for '{}':\n>>> {source} has value {}\n>>> {name} has value {}",
                        String::from_utf8_lossy(key),
                        String::from_utf8_lossy(previous),
                        String::from_utf8_lossy(value)
                    );
                }
                continue;
            }
            required.insert(key.to_vec(), (value.to_vec(), name.to_owned()));
        }
    }
    Ok(())
}

/// Split a directive's `key=value` argument; both halves must be non-empty.
fn key_value<'v>(object: &CoffObject<'_>, option: &str, argument: &'v [u8]) -> Result<(&'v [u8], &'v [u8])> {
    match argument.iter().position(|&byte| byte == b'=') {
        Some(equal) if equal != 0 && equal + 1 != argument.len() => Ok((&argument[..equal], &argument[equal + 1..])),
        _ => bail!("{}: {option} has invalid argument `{}`", object.name, String::from_utf8_lossy(argument)),
    }
}

/// Only the declared table bytes, with offsets relative to its size word.
#[derive(Clone, Copy)]
struct StringTable<'a> {
    start: usize,
    bytes: &'a [u8],
    last_nul: Option<usize>,
}
impl<'a> StringTable<'a> {
    fn new(start: usize, bytes: &'a [u8]) -> Self {
        let last_nul = bytes.get(4..).and_then(|payload| memchr::memrchr(0, payload)).map(|at| at + 4);
        Self { start, bytes, last_nul }
    }
    #[inline]
    fn name(&self, object: &str, offset: usize, kind: &str, index: usize) -> Result<&'a [u8]> {
        if offset < 4 || self.last_nul.is_none_or(|nul| offset > nul) {
            return self.error(object, offset, kind, index);
        }
        let tail = &self.bytes[offset..];
        Ok(&tail[..memchr::memchr(0, tail).expect("validated string terminator")])
    }

    #[cold]
    #[inline(never)]
    fn error(&self, object: &str, offset: usize, kind: &str, index: usize) -> Result<&'a [u8]> {
        if offset < 4 {
            bail!("{object}: {kind} {index} has invalid string-table offset {offset}");
        }
        self.start.checked_add(offset).context("COFF string offset overflow")?;
        if offset > self.bytes.len() {
            bail!("{object}: {kind} {index} string-table offset {offset} is out of bounds");
        }
        bail!("{object}: {kind} {index} string is not NUL-terminated")
    }
}

/// Windows resource streams start with a null resource header. Build systems
/// such as SCons can give these files an .obj extension; inspect their bytes.
/// A link's table of symbol-name IDs, which objects' `name_ids` refer to.
pub trait SymbolNames: Send + Sync {
    /// The table's identity (`CoffObject::name_ids`'s `table`).
    fn table(&self) -> u64;
    /// How many IDs it has given: each is less.
    fn count(&self) -> usize;
    fn lookup(&self, name: &[u8]) -> Option<usize>;
    /// `id`'s name's `bald_name_table::hash_slice`, where the table keeps it.
    fn hash(&self, id: usize) -> Option<u64> {
        let _ = id;
        None
    }
}
impl std::fmt::Debug for dyn SymbolNames + '_ {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SymbolNames({}, {} names)", self.table(), self.count())
    }
}
/// The link's finished name table, where extraction made one.
pub type Names<'a> = Option<&'a (dyn SymbolNames + 'a)>;

pub fn is_resource(data: &[u8]) -> bool {
    data.starts_with(&[0, 0, 0, 0, 32, 0, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0])
}

/// A quick magic check: COFF objects begin with a known machine word. (Import
/// libraries and archives are detected separately, before this.)
pub fn is_coff(data: &[u8]) -> bool {
    bald_coff_archive::is_bigobj(data)
        || !is_resource(data)
            && data.len() >= 20
            && (bald_binary_read::read_u16_le(data, 0).is_some_and(bald_coff_types::is_object_machine)
                || (bald_binary_read::read_u16_le(data, 0) == Some(IMAGE_FILE_MACHINE_UNKNOWN)
                    && bald_binary_read::read_u16_le(data, 2).is_some_and(|n| n != 0xffff)
                    && bald_binary_read::read_u16_le(data, 16) == Some(0)
                    && (bald_binary_read::read_u32_le(data, 8).is_some_and(|offset| offset >= 20)
                        || (bald_binary_read::read_u32_le(data, 8) == Some(0)
                            && bald_binary_read::read_u32_le(data, 12) == Some(0)))))
}
