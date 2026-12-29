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

/// Relocated DWARF sections of one object, in the order of [`SECTIONS`].
pub struct DebugSections {
    pub data: [Vec<u8>; SECTIONS.len()],
    pub big_endian: bool,
    pub bases: SectionBases,
}

/// Cache source lines per input file. When the complete list of sites is
/// known, a file with only one requested position needs just one line row.
#[derive(Default)]
pub struct SourceLines {
    sites: FxHashMap<usize, Option<(usize, u64)>>,
    lines: FxHashMap<(usize, bool), Option<LineTable>>,
    declarations: FxHashMap<usize, Option<LineTable>>,
}

impl SourceLines {
    /// Record the only position in each file, or None for multiple positions.
    pub fn for_sites(sites: impl Iterator<Item = (usize, usize, u64)>) -> Self {
        let mut result = Self::default();
        for (file, section, offset) in sites {
            let at = Some((section, offset));
            let requested = result.sites.entry(file).or_insert(at);
            if *requested != at {
                *requested = None;
            }
        }
        result
    }

    /// Look up the row, falling back to a variable's declaration for a
    /// reference in its initializer. A query outside the supplied set
    /// always gets the full table, even if a single row is already cached.
    pub fn find(
        &mut self,
        (file, section, offset): (usize, usize, u64),
        read: impl Fn() -> Option<DebugSections>,
        variable: impl FnOnce() -> Option<u64>,
    ) -> Option<SourceLine> {
        let single = self.sites.get(&file) == Some(&Some((section, offset)));
        let table = self.lines.entry((file, single)).or_insert_with(|| {
            let DebugSections { data, big_endian, bases } = read()?;
            let at = single.then(|| bases.base(section).and_then(|b| b.checked_add(offset)).unwrap_or_default());
            Some(LineTable::new(rows(&data, big_endian, at), data, bases))
        });
        if let Some(line) = table.as_ref()?.find(section, offset) {
            return Some(line);
        }
        let address = variable()?;
        let declarations = self.declarations.entry(file).or_insert_with(|| {
            let DebugSections { data, big_endian, bases } = read()?;
            Some(LineTable::variables(data, big_endian, bases))
        });
        declarations.as_ref()?.declared_at(section, address)
    }
}

/// Every unit's rows by address. A sequence's end has no line.
pub struct LineTable {
    rows: Rows,
    /// The sections that hold the file names.
    data: [Vec<u8>; SECTIONS.len()],
    bases: SectionBases,
}

impl LineTable {
    /// Read the tables in `data`, the bytes of [`SECTIONS`] with their
    /// relocations applied: an address is its section's in `bases` plus its
    /// offset.
    pub fn read(data: [Vec<u8>; SECTIONS.len()], big_endian: bool, bases: SectionBases) -> Self {
        Self::new(rows(&data, big_endian, None), data, bases)
    }

    /// The declarations of the variables `data` describes, each a row at the
    /// variable's address, for [`Self::declared_at`].
    pub fn variables(data: [Vec<u8>; SECTIONS.len()], big_endian: bool, bases: SectionBases) -> Self {
        Self::new(variables(&data, big_endian), data, bases)
    }

    fn new(rows: Rows, mut data: [Vec<u8>; SECTIONS.len()], bases: SectionBases) -> Self {
        // Drop what no name is in. That is most of the bytes unless a
        // compilation directory is in `.debug_info` itself.
        let mut used = [false; SECTIONS.len()];
        for file in &rows.files {
            for text in [Some(&file.name), file.dir.as_ref(), file.comp_dir.as_ref()].into_iter().flatten() {
                used[text.section] = true;
            }
        }
        for (bytes, _) in data.iter_mut().zip(used).filter(|&(_, used)| !used) {
            *bytes = Vec::new();
        }
        Self { rows, data, bases }
    }

    fn line(&self, (file, line): (u32, u64)) -> Option<SourceLine> {
        let file = self.rows.files.get(file as usize)?;
        let text = |text: &Text| {
            let rest = self.data[text.section].get(text.start..)?;
            Some(String::from_utf8_lossy(&rest[..rest.iter().position(|&byte| byte == 0)?]))
        };
        let name = text(&file.name)?.into_owned();
        let (dir, comp_dir) = (file.dir.as_ref().and_then(text), file.comp_dir.as_ref().and_then(text));
        let join = |dir: &str, name: &str| format!("{}/{name}", dir.trim_end_matches('/'));
        let gnu = match dir.as_deref() {
            _ if name.starts_with('/') => name.clone(),
            Some(dir) if dir.starts_with('/') => join(dir, &name),
            Some(dir) => comp_dir.as_deref().map_or_else(|| join(dir, &name), |comp| join(&join(comp, dir), &name)),
            None => comp_dir.as_deref().map_or_else(|| name.clone(), |comp| join(comp, &name)),
        };
        let full = dir.filter(|_| file.listed && !name.starts_with('/')).map(|dir| join(&dir, &name));
        Some(SourceLine { gnu, name, full, line })
    }

    /// The declaration of the variable that starts at `offset`.
    pub fn declared_at(&self, section: usize, offset: u64) -> Option<SourceLine> {
        let key = self.bases.base(section)?.checked_add(offset)?;
        let at = self.rows.lines.partition_point(|&(address, _)| address < key);
        let &(address, line) = self.rows.lines.get(at)?;
        self.line(line.filter(|_| address == key)?)
    }

    pub fn find(&self, section: usize, offset: u64) -> Option<SourceLine> {
        let base = self.bases.base(section)?;
        let key = base.checked_add(offset)?;
        let at = self.rows.lines.partition_point(|&(address, _)| address <= key);
        let &(address, line) = self.rows.lines.get(at.checked_sub(1)?)?;
        // Only a row of the same section.
        self.line(line.filter(|_| address >= base)?)
    }
}

/// A NUL-terminated string in one of the [`SECTIONS`].
struct Text {
    section: usize,
    start: usize,
}

/// A file of a line table. Its strings are only read for a line that is
/// reported: many files can name one long string.
struct SourceFile {
    name: Text,
    dir: Option<Text>,
    comp_dir: Option<Text>,
    /// Whether the table itself lists the directory.
    listed: bool,
}

#[derive(Default)]
struct Rows {
    files: Vec<SourceFile>,
    /// Addresses, each with a file and line. A table can have millions.
    lines: Vec<(u64, Option<(u32, u64)>)>,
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
    let text = |value| {
        if let gimli::AttributeValue::DebugStrRef(offset) = value {
            Some(Text { section: 3, start: offset.0 })
        } else if let gimli::AttributeValue::DebugLineStrRef(offset) = value {
            Some(Text { section: 4, start: offset.0 })
        } else {
            place(dwarf, dwarf.attr_string(unit, value).ok()?)
        }
    };
    let name = text(file.path_name())?;
    let dir = file.directory(header).and_then(text);
    let comp_dir = unit.comp_dir.and_then(|dir| place(dwarf, dir));
    // lld names the directory only when the table lists one: DWARF 4's
    // index 0 is the compilation directory it omits.
    let listed = header.version() >= 5 || file.directory_index() != 0;
    let at = u32::try_from(files.len()).ok()?;
    files.push(SourceFile { name, dir, comp_dir, listed });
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

enum UnitMatch {
    NoRow,
    Row { address: u64, location: Option<(u64, u64)> },
}

// A GNU warning often asks for just one location in a large unit. Track
// only the three registers that can affect it. Use gimli's reader and
// replay the original program for any layout or operation we cannot
// handle, including changes to the file table and tombstone addresses.
fn lookup(header: &gimli::LineProgramHeader<Reader<'_>>, mut lower: u64, upper: u64) -> Option<UnitMatch> {
    use gimli::{
        Reader as _,
        constants::{DwLne, DwLns},
    };
    if !matches!(header.version(), 4 | 5)
        || header.address_size() != 8
        || header.minimum_instruction_length() != 1
        || header.maximum_operations_per_instruction() != 1
        || header.line_base() != -5
        || header.line_range() != 14
        || header.opcode_base() != 13
    {
        return None;
    }
    let mut best = UnitMatch::NoRow;
    let (mut address, mut file, mut line) = (0u64, 1u64, 1u64);
    let mut input = header.raw_program_buf();
    while !input.is_empty() {
        let end = match DwLns(input.read_u8().ok()?) {
            // DWARF 6.2.5.1. With one byte per instruction and one
            // operation per instruction each advance is in bytes.
            DwLns(code @ 13..) => {
                let adjusted = code - 13;
                address = address.checked_add(u64::from(adjusted / 14))?;
                line = line.checked_add_signed(i64::from(adjusted % 14) - 5)?;
                false
            }
            gimli::DW_LNS_copy => false,
            gimli::DW_LNS_advance_pc => {
                address = address.checked_add(input.read_uleb128().ok()?)?;
                continue;
            }
            gimli::DW_LNS_advance_line => {
                line = line.checked_add_signed(input.read_sleb128().ok()?)?;
                continue;
            }
            gimli::DW_LNS_set_file => {
                file = input.read_uleb128().ok()?;
                continue;
            }
            gimli::DW_LNS_set_column | gimli::DW_LNS_set_isa => {
                if input.slice().first().is_some_and(|b| *b < 128) {
                    input.skip(1).ok()?;
                } else {
                    input.read_uleb128().ok()?;
                }
                continue;
            }
            gimli::DW_LNS_negate_stmt
            | gimli::DW_LNS_set_basic_block
            | gimli::DW_LNS_set_prologue_end
            | gimli::DW_LNS_set_epilogue_begin => continue,
            gimli::DW_LNS_const_add_pc => {
                address = address.checked_add((255 - 13) / 14)?;
                continue;
            }
            gimli::DW_LNS_fixed_advance_pc => {
                address = address.checked_add(u64::from(input.read_u16().ok()?))?;
                continue;
            }
            DwLns(0) => {
                let length = usize::try_from(input.read_uleb128().ok()?).ok()?;
                let mut payload = input.split(length).ok()?;
                match DwLne(payload.read_u8().ok()?) {
                    gimli::DW_LNE_end_sequence => true,
                    gimli::DW_LNE_set_address => {
                        let next = payload.read_u64().ok()?;
                        if next < address || next >= u64::MAX - 1 {
                            return None;
                        }
                        address = next;
                        continue;
                    }
                    gimli::DW_LNE_set_discriminator => {
                        payload.read_uleb128().ok()?;
                        continue;
                    }
                    _ => return None,
                }
            }
        };
        // Include equal addresses. The last row wins even if it ends
        // a sequence, and another sequence can start at any address.
        if (lower..=upper).contains(&address) {
            lower = address;
            best = UnitMatch::Row { address, location: (!end).then_some((file, line)) };
        }
        if end {
            (address, file, line) = (0, 1, 1);
        }
    }
    Some(best)
}

fn rows(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool, at: Option<u64>) -> Rows {
    let mut lower = FIRST_BASE;
    let upper = at.unwrap_or(u64::MAX);
    let mut rows = Rows::default();
    if data[2].is_empty() {
        return rows;
    }
    let dwarf = dwarf(data, big_endian);
    for unit in units(&dwarf) {
        let Some(program) = &unit.line_program else { continue };
        let mut known = Known::default();
        if let Some(upper) = at
            && let Some(result) = lookup(program.header(), lower, upper)
        {
            if let UnitMatch::Row { address, location } = result {
                lower = address;
                let location = location.and_then(|(file, line)| {
                    let file = source_file(&dwarf, &unit, program.header(), file, (&mut rows.files, &mut known))?;
                    Some((file, line))
                });
                rows.lines.clear();
                rows.lines.push((address, location));
            }
            continue;
        }
        let mut program_rows = program.clone().rows();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let address = row.address();
            if address < lower || address > upper {
                continue;
            }
            let line = row.line().map_or(0, std::num::NonZeroU64::get);
            let file = if row.end_sequence() {
                None
            } else {
                source_file(&dwarf, &unit, header, row.file_index(), (&mut rows.files, &mut known))
            };
            // The full table sorts stably and finds the last address
            // at or below the query. A later tie wins, even if it is
            // the end of a sequence. Other units can restart below it.
            if at.is_some() {
                lower = address;
                rows.lines.clear();
            }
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

/// Where `text`, which `dwarf` returned, is in the [`SECTIONS`].
fn place(dwarf: &gimli::Dwarf<Reader<'_>>, text: Reader<'_>) -> Option<Text> {
    use gimli::Section as _;
    let sections = [
        (0, dwarf.debug_info.reader()),
        (2, dwarf.debug_line.reader()),
        (3, dwarf.debug_str.reader()),
        (4, dwarf.debug_line_str.reader()),
    ];
    let start = text.slice().as_ptr().addr();
    sections.into_iter().find_map(|(section, bytes)| {
        let start = start.checked_sub(bytes.slice().as_ptr().addr())?;
        (start < bytes.len()).then_some(Text { section, start })
    })
}

#[cfg(test)]
mod tests {
    use super::{DebugSections, FIRST_BASE, LineTable, SECTIONS, SectionBases, SourceLines};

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
    fn one_warning_keeps_the_last_row_at_the_best_address() {
        let mut data = sections(&["/code".into()], 4);
        // Add overlapping sequences in reverse address order. A tie with a
        // new sequence replaces an end row, and a later end can win a tie.
        for (start, delta) in [(4, 30), (1, 40)] {
            data[2].extend([0, 9, 2]);
            data[2].extend((FIRST_BASE + start).to_le_bytes());
            // Advance line, copy, advance address by two, end sequence.
            data[2].extend([3, delta, 1, 2, 2, 0, 1, 1]);
        }
        let length = data[2].len() as u32 - 4;
        data[2][..4].copy_from_slice(&length.to_le_bytes());
        let all = LineTable::read(data.clone(), false, SectionBases::new([8]));
        assert_eq!(all.find(0, 4).unwrap().line, 31);
        assert!(all.find(0, 3).is_none());
        for offset in 0..8 {
            let at = (17, 0, offset);
            let mut cache = SourceLines::for_sites([at, at].into_iter());
            let read = || Some(DebugSections { data: data.clone(), big_endian: false, bases: SectionBases::new([8]) });
            let expected = all.find(0, offset).map(|row| row.line);
            assert_eq!(cache.find(at, read, || None).map(|row| row.line), expected);
            assert!(cache.lines[&(17, true)].as_ref().unwrap().rows.lines.len() <= 1);
            let again = cache.find(at, || panic!("read twice"), || None);
            assert_eq!(again.map(|row| row.line), expected);
            // Requests outside the original set must use the complete table.
            assert_eq!(cache.find((17, 0, 1), read, || None).unwrap().line, 41);
        }
    }

    #[test]
    fn multiple_warning_sites_share_the_complete_line_table() {
        let first = (0, 0, 1);
        let last = (0, 0, 8);
        let mut cache = SourceLines::for_sites([first, last, last].into_iter());
        let read = || {
            Some(DebugSections {
                data: sections(&["src".into()], 12),
                big_endian: false,
                bases: SectionBases::new([16]),
            })
        };
        assert_eq!(cache.find(first, read, || None).unwrap().line, 2);
        assert_eq!(cache.find(last, || panic!("read twice"), || None).unwrap().line, 9);
    }

    #[test]
    fn units_that_share_a_line_program_are_read_once() {
        // Reading 100 rows for each would take half a gigabyte.
        let mut directories: Vec<String> = (0..50_000).map(|unit| format!("/{unit}")).collect();
        directories.push("/last".to_owned());
        let table = LineTable::read(sections(&directories, 100), false, SectionBases::new([200]));
        assert_eq!(table.rows.lines.len(), 101);
        assert_eq!(table.rows.files.len(), 1);
        let line = table.find(0, 50).unwrap();
        assert_eq!((&*line.name, line.full), ("a.c", None));
        assert_eq!(line.gnu, "/last/a.c");
        assert_eq!(table.find(0, 51).unwrap().line, line.line + 1);
        assert!(table.find(0, 150).is_none());
    }

    #[test]
    fn many_files_can_name_parts_of_one_long_string() {
        const FILES: u32 = 10_000;
        let sized = |body: Vec<u8>| [&(body.len() as u32).to_le_bytes()[..], &body].concat();
        let mut data = sections(&[], 0);
        data[0] = sized(vec![5, 0, 1, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, b'/', b'c', 0]);
        // Joining every path would take two gigabytes.
        data[4] = [b"dir\0", &[b'x'; 100_000][..], b"\0"].concat();
        let mut header = vec![1, 1, 1, 0xfb, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];
        // One directory and the files, each an offset in `.debug_line_str`.
        header.extend([1, 1, 0x1f, 1, 0, 0, 0, 0, 1, 1, 0x1f, 0x80 | (FILES & 127) as u8, (FILES >> 7) as u8]);
        header.extend((0..FILES).flat_map(|file| (4 + file).to_le_bytes()));
        let mut line = [&[5, 0, 8, 0], &(header.len() as u32).to_le_bytes()[..], &header].concat();
        line.extend([&[0, 9, 2][..], &FIRST_BASE.to_le_bytes()].concat());
        // DW_LNS_set_file and a row for each.
        line.extend((0..FILES).flat_map(|file| [4, 0x80 | (file & 127) as u8, (file >> 7) as u8, 13 + 14 + 6]));
        line.extend([0, 1, 1]);
        data[2] = sized(line);
        let table = LineTable::read(data, false, SectionBases::new([20_000]));
        let line = table.find(0, 7).unwrap();
        assert_eq!((line.line, line.name.len()), (8, 100_000 - 6));
        assert_eq!(line.full, Some(format!("dir/{}", line.name)));
        assert_eq!(line.gnu, format!("/c/dir/{}", line.name));
    }

    #[test]
    fn one_warning_tracks_only_the_address_file_and_line() {
        let mut data = sections(&["src".into()], 0);
        let program = &mut data[2];
        program.truncate(program.len() - 3);
        program.extend([1, 2, 0x81, 1, 3, 0xc1, 0, 3, 0x7e]); // copy, advance by 129 bytes and 65 - 2 lines
        program.extend([5, 0xa0, 1, 6, 7, 10, 11, 12, 4, 0, 2, 4, 3, 1]); // column, flags, ISA, discriminator, copy
        program.extend([8, 9, 2, 0, 33]); // constant advance, fixed advance, special opcode
        program.extend([4, 2, 2, 1, 1, 4, 1, 2, 1, 1]); // switch files for one row
        program.extend([2, 1, 0, 1, 1]);
        let length = program.len() as u32 - 4;
        program[..4].copy_from_slice(&length.to_le_bytes());
        let dwarf = super::dwarf(&data, false);
        let unit = super::units(&dwarf).next().unwrap();
        let program = unit.line_program.unwrap();
        let all = LineTable::read(data.clone(), false, SectionBases::new([160]));
        for (offset, start, location) in [
            (128, 0, Some((1, 1))),
            (129, 129, Some((1, 64))),
            (148, 129, Some((1, 64))),
            (149, 149, Some((1, 65))),
            (150, 150, Some((2, 65))),
            (151, 151, Some((1, 65))),
            (153, 152, None),
        ] {
            let result = super::lookup(program.header(), FIRST_BASE, FIRST_BASE + offset);
            let Some(super::UnitMatch::Row { address, location: found }) = result else { panic!("no row at {offset}") };
            assert_eq!((address, found), (FIRST_BASE + start, location));
            let at = (17, 0, offset);
            let mut cache = SourceLines::for_sites([at].into_iter());
            let read =
                || Some(DebugSections { data: data.clone(), big_endian: false, bases: SectionBases::new([160]) });
            let one = cache.find(at, read, || None);
            assert_eq!(one.map(|row| row.line), all.find(0, offset).map(|row| row.line));
        }
    }

    #[test]
    fn incomplete_or_unsupported_programs_restart_with_the_original_reader() {
        for tail in [
            &[3, 0x7c, 1][..],                     // line number would go negative
            &[0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], // backwards address
            &[0, 2, 0x80, 1, 1],                   // unknown extended opcode
            &[2, 0x80],                            // incomplete operand
        ] {
            let mut data = sections(&["src".into()], 1);
            let program = &mut data[2];
            program.truncate(program.len() - 3);
            program.extend(tail);
            let length = program.len() as u32 - 4;
            program[..4].copy_from_slice(&length.to_le_bytes());
            let dwarf = super::dwarf(&data, false);
            let unit = super::units(&dwarf).next().unwrap();
            let header = unit.line_program.as_ref().unwrap().header();
            assert!(super::lookup(header, FIRST_BASE, FIRST_BASE + 1).is_none());
            let all = LineTable::read(data.clone(), false, SectionBases::new([8]));
            let at = (17, 0, 1);
            let mut cache = SourceLines::for_sites([at].into_iter());
            let read = || Some(DebugSections { data: data.clone(), big_endian: false, bases: SectionBases::new([8]) });
            let one = cache.find(at, read, || None);
            assert_eq!(one.unwrap().line, all.find(0, 1).unwrap().line);
        }
    }

    #[test]
    fn a_later_file_definition_does_not_name_an_earlier_row() {
        let mut data = sections(&["src".into()], 0);
        let program = &mut data[2];
        program.truncate(program.len() - 3);
        // File 2 is missing at offset 0. Define it before the next row.
        program.extend([4, 2, 1, 2, 1]); // set_file, copy, advance_pc
        program.extend(b"\0\x08\x03b.c\0\0\0\0"); // DW_LNE_define_file
        program.extend([1, 2, 1, 0, 1, 1]); // copy, advance_pc, end_sequence
        let length = program.len() as u32 - 4;
        program[..4].copy_from_slice(&length.to_le_bytes());
        let all = LineTable::read(data.clone(), false, SectionBases::new([8]));
        for (offset, expected) in [(0, None), (1, Some("b.c")), (2, None)] {
            let at = (17, 0, offset);
            let mut cache = SourceLines::for_sites([at].into_iter());
            let read = || Some(DebugSections { data: data.clone(), big_endian: false, bases: SectionBases::new([8]) });
            let one = cache.find(at, read, || None);
            assert_eq!(one.as_ref().map(|row| row.name.as_str()), expected);
            assert_eq!(all.find(0, offset).as_ref().map(|row| row.name.as_str()), expected);
        }
    }
}
