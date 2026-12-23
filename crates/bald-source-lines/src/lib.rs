//! Source lines read from an object file's DWARF line tables, for the
//! diagnostics that say where a reference or a definition is.

/// Where a line-table row puts code: its file as each reference names it.
#[derive(Clone)]
pub struct SourceLine {
    /// GNU's path: the file under its directory, under the compilation
    /// directory when that is relative.
    pub gnu: String,
    /// The table's file name, as lld prints it first.
    pub name: String,
    /// The file under the directory the table itself names, if any (lld's
    /// parenthesized path).
    pub full: Option<String>,
    pub line: u64,
}

/// The lowest address a section gets: a field no relocation filled is below.
const FIRST_BASE: u64 = 0x1000;

/// Distinct addresses for an object's sections, which all start at 0 in the
/// file. They fit the 4-byte addresses of 32-bit objects.
pub struct SectionBases(Vec<u64>);

impl SectionBases {
    pub fn new(sizes: impl IntoIterator<Item = u64>) -> Self {
        let mut next = FIRST_BASE;
        let base = |size: u64| {
            let base = next;
            // A gap, so that one section's end is not the next one's start.
            next = next.saturating_add(size).saturating_add(16);
            base
        };
        Self(sizes.into_iter().map(base).collect())
    }

    pub fn base(&self, section: usize) -> Option<u64> {
        self.0.get(section).copied()
    }
}

/// The debug sections a line table reads, in the order [`LineTable::read`]
/// takes them.
///
/// Clang's DWARF 5 units keep their first address in `.debug_addr`, and
/// cannot be read without it.
pub const SECTIONS: [&[u8]; 7] = [
    b".debug_info",
    b".debug_abbrev",
    b".debug_line",
    b".debug_str",
    b".debug_line_str",
    b".debug_str_offsets",
    b".debug_addr",
];

/// Every unit's rows by address. A sequence's end has no line.
pub struct LineTable {
    rows: Vec<(u64, Option<SourceLine>)>,
    bases: SectionBases,
}

impl LineTable {
    /// Read the tables in `data`, the bytes of [`SECTIONS`] with their
    /// relocations applied: an address is its section's in `bases` plus its
    /// offset.
    pub fn read(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool, bases: SectionBases) -> Self {
        Self { rows: rows(data, big_endian), bases }
    }

    /// The declarations of the variables `data` describes, each a row at the
    /// variable's address, for [`Self::declared_at`].
    pub fn variables(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool, bases: SectionBases) -> Self {
        Self { rows: variables(data, big_endian), bases }
    }

    /// The declaration of the variable that starts at `offset`.
    pub fn declared_at(&self, section: usize, offset: u64) -> Option<&SourceLine> {
        let key = self.bases.base(section)?.checked_add(offset)?;
        let at = self.rows.partition_point(|&(address, _)| address < key);
        let (address, line) = self.rows.get(at)?;
        line.as_ref().filter(|_| *address == key)
    }

    pub fn find(&self, section: usize, offset: u64) -> Option<&SourceLine> {
        let base = self.bases.base(section)?;
        let key = base.checked_add(offset)?;
        let at = self.rows.partition_point(|&(address, _)| address <= key);
        let (address, line) = self.rows.get(at.checked_sub(1)?)?;
        // Only a row of the same section.
        line.as_ref().filter(|_| *address >= base)
    }
}

type Rows = Vec<(u64, Option<SourceLine>)>;

/// The sections in `data`, in the order of [`SECTIONS`].
fn dwarf(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> gimli::Dwarf<Reader<'_>> {
    let endian = if big_endian { gimli::RunTimeEndian::Big } else { gimli::RunTimeEndian::Little };
    let slice = |index: usize| gimli::EndianSlice::new(&data[index], endian);
    let mut dwarf = gimli::Dwarf {
        debug_info: slice(0).into(),
        debug_abbrev: slice(1).into(),
        debug_line: slice(2).into(),
        debug_str: slice(3).into(),
        debug_line_str: slice(4).into(),
        debug_str_offsets: slice(5).into(),
        debug_addr: slice(6).into(),
        ..Default::default()
    };
    dwarf.populate_abbreviations_cache(gimli::AbbreviationsCacheStrategy::Duplicates);
    dwarf
}

/// Line `line` of the file with `index` in a unit's line table.
fn source_line(
    dwarf: &gimli::Dwarf<Reader<'_>>,
    unit: &gimli::Unit<Reader<'_>>,
    header: &gimli::LineProgramHeader<Reader<'_>>,
    index: u64,
    line: u64,
) -> Option<SourceLine> {
    let file = header.file(index)?;
    let name = text(dwarf, unit, file.path_name())?;
    let dir = file.directory(header).and_then(|dir| text(dwarf, unit, dir));
    let comp_dir = unit.comp_dir.map(|dir| String::from_utf8_lossy(dir.slice()));
    // lld names the directory only when the table lists one: DWARF 4's
    // index 0 is the compilation directory it omits.
    let listed = header.version() >= 5 || file.directory_index() != 0;
    let join = |dir: &str, name: &str| format!("{}/{name}", dir.trim_end_matches('/'));
    let gnu = match dir.as_deref() {
        _ if name.starts_with('/') => name.clone(),
        Some(dir) if dir.starts_with('/') => join(dir, &name),
        Some(dir) => comp_dir.as_deref().map_or_else(|| join(dir, &name), |comp| join(&join(comp, dir), &name)),
        None => comp_dir.as_deref().map_or_else(|| name.clone(), |comp| join(comp, &name)),
    };
    let full = dir.filter(|_| listed && !name.starts_with('/')).map(|dir| join(&dir, &name));
    Some(SourceLine { gnu, name, full, line })
}

fn rows(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> Rows {
    let mut rows = Vec::new();
    if data[2].is_empty() {
        return rows;
    }
    let dwarf = dwarf(data, big_endian);
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = unit.line_program.clone() else { continue };
        let mut program_rows = program.rows();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let address = row.address();
            if address < FIRST_BASE {
                continue;
            }
            let line = row.line().map_or(0, std::num::NonZeroU64::get);
            let found =
                if row.end_sequence() { None } else { source_line(&dwarf, &unit, header, row.file_index(), line) };
            rows.push((address, found));
        }
    }
    rows.sort_by_key(|&(address, _)| address);
    rows
}

fn variables(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> Rows {
    let mut found = Vec::new();
    let dwarf = dwarf(data, big_endian);
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = &unit.line_program else { continue };
        let mut entries = unit.entries();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() == gimli::DW_TAG_variable
                && let Some(address) = static_address(&dwarf, &unit, entry).filter(|&address| address >= FIRST_BASE)
                && let Some((file, line)) = declaration(&unit, entry)
                && let Some(line) = source_line(&dwarf, &unit, program.header(), file, line)
            {
                found.push((address, Some(line)));
            }
        }
    }
    found.sort_by_key(|&(address, _)| address);
    found
}

type Entry<'a> = gimli::DebuggingInformationEntry<Reader<'a>>;

/// The address of a variable whose location is one.
fn static_address(dwarf: &gimli::Dwarf<Reader<'_>>, unit: &gimli::Unit<Reader<'_>>, entry: &Entry<'_>) -> Option<u64> {
    let mut location = entry.attr_value(gimli::DW_AT_location)?.exprloc_value()?.0;
    let operation = gimli::Operation::parse(&mut location, unit.encoding()).ok()?;
    if let gimli::Operation::Address { address } = operation {
        Some(address)
    } else if let gimli::Operation::AddressIndex { index } = operation {
        dwarf.address(unit, index).ok()
    } else {
        None
    }
}

/// The file and line that declare a variable. A definition apart from its
/// declaration (a C++ static member) may name either on the declaration only.
fn declaration(unit: &gimli::Unit<Reader<'_>>, entry: &Entry<'_>) -> Option<(u64, u64)> {
    let on = |entry: &Entry<'_>| {
        let file = entry.attr_value(gimli::DW_AT_decl_file)?;
        let file = if let gimli::AttributeValue::FileIndex(index) = file { index } else { file.udata_value()? };
        Some((file, entry.attr_value(gimli::DW_AT_decl_line)?.udata_value()?))
    };
    on(entry).or_else(|| {
        let gimli::AttributeValue::UnitRef(offset) = entry.attr_value(gimli::DW_AT_specification)? else {
            return None;
        };
        on(&unit.entry(offset).ok()?)
    })
}

type Reader<'a> = gimli::EndianSlice<'a, gimli::RunTimeEndian>;

fn text<'a>(
    dwarf: &gimli::Dwarf<Reader<'a>>,
    unit: &gimli::Unit<Reader<'a>>,
    value: gimli::AttributeValue<Reader<'a>>,
) -> Option<String> {
    dwarf.attr_string(unit, value).ok().map(|s| String::from_utf8_lossy(s.slice()).into_owned())
}
