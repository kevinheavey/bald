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

    pub fn find(&self, section: usize, offset: u64) -> Option<&SourceLine> {
        let base = self.bases.base(section)?;
        let key = base.checked_add(offset)?;
        let at = self.rows.partition_point(|&(address, _)| address <= key);
        let (address, line) = self.rows.get(at.checked_sub(1)?)?;
        // Only a row of the same section.
        line.as_ref().filter(|_| *address >= base)
    }
}

fn rows(data: &[Vec<u8>; SECTIONS.len()], big_endian: bool) -> Vec<(u64, Option<SourceLine>)> {
    let mut rows = Vec::new();
    if data[2].is_empty() {
        return rows;
    }
    let endian = if big_endian { gimli::RunTimeEndian::Big } else { gimli::RunTimeEndian::Little };
    let slice = |index: usize| gimli::EndianSlice::new(&data[index], endian);
    let dwarf = gimli::Dwarf {
        debug_info: slice(0).into(),
        debug_abbrev: slice(1).into(),
        debug_line: slice(2).into(),
        debug_str: slice(3).into(),
        debug_line_str: slice(4).into(),
        debug_str_offsets: slice(5).into(),
        debug_addr: slice(6).into(),
        ..Default::default()
    };
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = unit.line_program.clone() else { continue };
        let comp_dir = unit.comp_dir.map(|dir| String::from_utf8_lossy(dir.slice()).into_owned());
        let mut program_rows = program.rows();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let address = row.address();
            if address < FIRST_BASE {
                continue;
            }
            if row.end_sequence() {
                rows.push((address, None));
                continue;
            }
            let line = row.line().map_or(0, std::num::NonZeroU64::get);
            let entry = row.file(header).and_then(|file| {
                let name = text(&dwarf, &unit, file.path_name())?;
                let dir = file.directory(header).and_then(|dir| text(&dwarf, &unit, dir));
                // lld names the directory only when the table lists one:
                // DWARF 4's index 0 is the compilation directory it omits.
                let listed = header.version() >= 5 || file.directory_index() != 0;
                Some((name, dir, listed))
            });
            let Some((name, dir, listed)) = entry else {
                rows.push((address, None));
                continue;
            };
            let join = |dir: &str, name: &str| format!("{}/{name}", dir.trim_end_matches('/'));
            let gnu = match dir.as_deref() {
                _ if name.starts_with('/') => name.clone(),
                Some(dir) if dir.starts_with('/') => join(dir, &name),
                Some(dir) => comp_dir.as_deref().map_or_else(|| join(dir, &name), |comp| join(&join(comp, dir), &name)),
                None => comp_dir.as_deref().map_or_else(|| name.clone(), |comp| join(comp, &name)),
            };
            let full = dir.filter(|_| listed && !name.starts_with('/')).map(|dir| join(&dir, &name));
            rows.push((address, Some(SourceLine { gnu, name, full, line })));
        }
    }
    rows.sort_by_key(|&(address, _)| address);
    rows
}

type Reader<'a> = gimli::EndianSlice<'a, gimli::RunTimeEndian>;

fn text<'a>(
    dwarf: &gimli::Dwarf<Reader<'a>>,
    unit: &gimli::Unit<Reader<'a>>,
    value: gimli::AttributeValue<Reader<'a>>,
) -> Option<String> {
    dwarf.attr_string(unit, value).ok().map(|s| String::from_utf8_lossy(s.slice()).into_owned())
}
