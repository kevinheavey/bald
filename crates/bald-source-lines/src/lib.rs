//! Source lines read from an object file's DWARF line tables, for the
//! diagnostics that say where a reference or a definition is.

use rustc_hash::FxHashMap;

/// Where a line-table row puts code: its file as each reference names it.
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
    rows: Rows,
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
    pub fn declared_at(&self, section: usize, offset: u64) -> Option<SourceLine> {
        let key = self.bases.base(section)?.checked_add(offset)?;
        let at = self.rows.lines.partition_point(|&(address, _)| address < key);
        let &(address, line) = self.rows.lines.get(at)?;
        self.rows.line(line.filter(|_| address == key)?)
    }

    pub fn find(&self, section: usize, offset: u64) -> Option<SourceLine> {
        let base = self.bases.base(section)?;
        let key = base.checked_add(offset)?;
        let at = self.rows.lines.partition_point(|&(address, _)| address <= key);
        let &(address, line) = self.rows.lines.get(at.checked_sub(1)?)?;
        // Only a row of the same section.
        self.rows.line(line.filter(|_| address >= base)?)
    }
}

/// A file as each reference names it, for [`SourceLine`].
struct SourceFile {
    gnu: String,
    name: String,
    full: Option<String>,
}

#[derive(Default)]
struct Rows {
    files: Vec<SourceFile>,
    /// Addresses, each with a file and line. A table can have millions.
    lines: Vec<(u64, Option<(u32, u64)>)>,
}

impl Rows {
    fn line(&self, (file, line): (u32, u64)) -> Option<SourceLine> {
        let SourceFile { gnu, name, full } = self.files.get(file as usize)?;
        Some(SourceLine { gnu: gnu.clone(), name: name.clone(), full: full.clone(), line })
    }
}

/// Where in `Rows::files` the files of one unit are, by their line-table index.
type Known = FxHashMap<u64, u32>;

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

/// The place in `files` of the file with `index` in a unit's line table.
fn source_file(
    dwarf: &gimli::Dwarf<Reader<'_>>,
    unit: &gimli::Unit<Reader<'_>>,
    header: &gimli::LineProgramHeader<Reader<'_>>,
    index: u64,
    (files, known): (&mut Vec<SourceFile>, &mut Known),
) -> Option<u32> {
    if let Some(&file) = known.get(&index) {
        return Some(file);
    }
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
    let at = u32::try_from(files.len()).ok()?;
    files.push(SourceFile { gnu, name, full });
    known.insert(index, at);
    Some(at)
}

/// The units whose line programs to read. Type units name the program of
/// their compile unit: of the units that share one, only the last, whose rows
/// [`LineTable::find`] would find among equal ones.
fn units<'a>(dwarf: &gimli::Dwarf<Reader<'a>>) -> impl Iterator<Item = gimli::Unit<Reader<'a>>> {
    let mut units = Vec::new();
    let mut last = FxHashMap::default();
    let mut headers = dwarf.units();
    while let Ok(Some(header)) = headers.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = &unit.line_program else { continue };
        let program = (program.header().offset().0, program.header().address_size());
        if let Some(earlier) = last.insert(program, units.len()) {
            units[earlier] = None;
        }
        units.push(Some(unit));
    }
    units.into_iter().flatten()
}

fn rows(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> Rows {
    let mut rows = Rows::default();
    if data[2].is_empty() {
        return rows;
    }
    let dwarf = dwarf(data, big_endian);
    for unit in units(&dwarf) {
        let Some(program) = unit.line_program.clone() else { continue };
        let mut known = Known::default();
        let mut program_rows = program.rows();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let address = row.address();
            if address < FIRST_BASE {
                continue;
            }
            let line = row.line().map_or(0, std::num::NonZeroU64::get);
            let file = if row.end_sequence() {
                None
            } else {
                source_file(&dwarf, &unit, header, row.file_index(), (&mut rows.files, &mut known))
            };
            rows.lines.push((address, file.map(|file| (file, line))));
        }
    }
    rows.lines.sort_by_key(|&(address, _)| address);
    rows
}

fn variables(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> Rows {
    let mut found = Rows::default();
    let dwarf = dwarf(data, big_endian);
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = &unit.line_program else { continue };
        let mut known = Known::default();
        let mut entries = unit.entries();
        while let Ok(Some(entry)) = entries.next_dfs() {
            if entry.tag() == gimli::DW_TAG_variable
                && let Some(address) = static_address(&dwarf, &unit, entry).filter(|&address| address >= FIRST_BASE)
                && let Some((file, line)) = declaration(&unit, entry)
                && let Some(file) = source_file(&dwarf, &unit, program.header(), file, (&mut found.files, &mut known))
            {
                found.lines.push((address, Some((file, line))));
            }
        }
    }
    found.lines.sort_by_key(|&(address, _)| address);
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

#[cfg(test)]
mod tests {
    use super::{FIRST_BASE, LineTable, SECTIONS, SectionBases};

    /// DWARF 4 units that all name one line program, each with its own
    /// compilation directory, and a program of `lines` one-byte rows.
    fn sections(directories: &[String], lines: u8) -> [Vec<u8>; SECTIONS.len()] {
        let sized = |body: Vec<u8>| [&(body.len() as u32).to_le_bytes()[..], &body].concat();
        // DW_TAG_compile_unit with DW_AT_stmt_list and DW_AT_comp_dir.
        let abbreviations = vec![1, 0x11, 0, 0x10, 0x17, 0x1b, 0x08, 0, 0, 0];
        let unit =
            |directory: &String| sized([&[4, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0], directory.as_bytes(), &[0]].concat());
        let info = directories.iter().flat_map(unit).collect();
        let mut header = vec![1, 1, 1, 0xfb, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];
        header.extend(b"\0a.c\0\0\0\0\0");
        let mut line = [&[4, 0], &(header.len() as u32).to_le_bytes()[..], &header].concat();
        // DW_LNE_set_address, then rows that advance both by one.
        line.extend([&[0, 9, 2][..], &FIRST_BASE.to_le_bytes()].concat());
        line.extend((0..lines).map(|_| 13 + 14 + 6));
        line.extend([0, 1, 1]);
        [info, abbreviations, sized(line), Vec::new(), Vec::new(), Vec::new(), Vec::new()]
    }

    #[test]
    fn units_that_share_a_line_program_are_read_once() {
        // Reading 100 rows for each would take half a gigabyte.
        let mut directories: Vec<String> = (0..50_000).map(|unit| format!("/{unit}")).collect();
        directories.push("/last".to_owned());
        let table = LineTable::read(&sections(&directories, 100), false, SectionBases::new([200]));
        assert_eq!(table.rows.lines.len(), 101);
        assert_eq!(table.rows.files.len(), 1);
        let line = table.find(0, 50).unwrap();
        assert_eq!((&*line.name, line.full), ("a.c", None));
        assert_eq!(line.gnu, "/last/a.c");
        assert_eq!(table.find(0, 51).unwrap().line, line.line + 1);
        assert!(table.find(0, 150).is_none());
    }
}
