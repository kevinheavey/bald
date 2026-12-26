//! Where in an object an address is, for a diagnostic: the source line or
//! file its DWARF gives, and the symbol around it.
use bald_macho_ids::{InputSectionId, ObjectId};
use bald_macho_input::MachoObject;
use bald_macho_names::diagnostic_symbol;
use bald_macho_types::{RelocationInfo, Segment};
use rustc_hash::FxHashMap;
use std::borrow::Cow;

/// An object's line table.
#[derive(Default)]
struct Rows {
    files: Vec<String>,
    /// Each row's file and line by address in the object, `None` past a
    /// sequence's end.
    lines: Vec<(u64, Option<(usize, u64)>)>,
}
type Reader<'a> = gimli::EndianSlice<'a, gimli::LittleEndian>;

pub struct Places<'a> {
    objects: &'a [MachoObject<'a>],
    demangle: bool,
    /// Each object's rows and symbols, read on its first mention.
    rows: FxHashMap<usize, Rows>,
    starts: FxHashMap<usize, Vec<Start>>,
    /// Each object's source file, for a place no row covers.
    files: FxHashMap<usize, Option<String>>,
}

impl<'a> Places<'a> {
    pub fn new(objects: &'a [MachoObject<'a>], demangle: bool) -> Self {
        Self {
            objects,
            demangle,
            rows: FxHashMap::default(),
            starts: FxHashMap::default(),
            files: FxHashMap::default(),
        }
    }

    /// `offset` in an object's section, as ld64.lld names it after
    /// `>>> referenced by `.
    pub fn reference(&mut self, object: usize, section: usize, offset: u64) -> String {
        let place = self.location(object, section, offset);
        match self.source(object, section, offset) {
            Some(source) => format!("{source}\n>>>               {place}"),
            None => place,
        }
    }

    /// `file:(symbol _name+0x4)`, or the section when no symbol is around it.
    fn location(&mut self, object: usize, section: usize, offset: u64) -> String {
        let starts = self.starts.entry(object).or_insert_with(|| starts(&self.objects[object]));
        let object = &self.objects[object];
        let input = &object.sections[section];
        let address = input.addr.wrapping_add(offset);
        match around(starts, section, address) {
            Some(index) => {
                let symbol = &object.symbols[index];
                let name = diagnostic_symbol(object.sym_name(symbol), self.demangle);
                format!("{}:(symbol {name}+{:#x})", object.name, address - symbol.n_value)
            }
            None => format!("{}:({},{}+{offset:#x})", object.name, input.segname, input.sectname),
        }
    }

    /// Where an object defines a symbol, for after `>>> defined in `.
    pub fn definition(&mut self, object: usize, symbol: usize) -> String {
        let input = &self.objects[object];
        let entry = &input.symbols[symbol];
        let source = entry.is_defined_sect().then(|| input.sym_sect[symbol].index()).and_then(|section| {
            let offset = entry.n_value.checked_sub(input.sections.get(section)?.addr)?;
            self.source(object, section, offset)
        });
        match source {
            Some(source) => format!("{source}\n>>>            {}", input.name),
            None => input.name.clone(),
        }
    }

    /// The source line of code, or else the object's source file.
    fn source(&mut self, object: usize, section: usize, offset: u64) -> Option<String> {
        let input = &self.objects[object];
        let rows = self.rows.entry(object).or_insert_with(|| rows(input).unwrap_or_default());
        let address = input.sections[section].addr.checked_add(offset)?;
        let row = rows.lines.partition_point(|&(start, _)| start <= address).checked_sub(1);
        let line = row.and_then(|row| rows.lines[row].1);
        line.map(|(file, line)| shown(&rows.files[file], &format!(":{line}"))).or_else(|| {
            let file = self.files.entry(object).or_insert_with(|| {
                bald_macho_sans_debug::source_path(|name| dwarf_section(input, name)).map(|path| shown(&path, ""))
            });
            file.clone()
        })
    }
}

/// A symbol's section, address, whether it is external, and index.
type Start = (usize, u64, bool, usize);

/// The symbols of `object` that a place is named after, in order.
fn starts(object: &MachoObject<'_>) -> Vec<Start> {
    // Assembler-made labels (`ltmp0`, `L...`) say less than a name beside them.
    let label = |name: &[u8]| name.starts_with(b"ltmp") || name.starts_with(b"L");
    let mut starts: Vec<Start> = (object.symbols.iter().zip(&object.sym_sect).enumerate())
        .filter(|(_, (symbol, _))| {
            let name = object.sym_name(symbol);
            !symbol.is_stab() && symbol.is_defined_sect() && !name.is_empty() && !label(name)
        })
        .map(|(index, (symbol, section))| (section.index(), symbol.n_value, symbol.is_ext(), index))
        .collect();
    starts.sort_unstable();
    starts
}

/// The last of `starts` at or before `address` in `section`.
fn around(starts: &[Start], section: usize, address: u64) -> Option<usize> {
    let after = starts.partition_point(|&(home, start, ..)| (home, start) <= (section, address));
    let &(home, .., index) = starts.get(after.checked_sub(1)?)?;
    (home == section).then_some(index)
}

/// As ld64.lld: a file's name, then its path if it has one.
fn shown(path: &str, line: &str) -> String {
    match path.rsplit_once('/') {
        Some((_, file)) => format!("{file}{line} ({path}{line})"),
        None => format!("{path}{line}"),
    }
}

/// The relocations of a link whose target their field cannot reach. Several
/// threads relocate sections and add to it, each section's in order.
#[derive(Default)]
pub struct Overflows(bald_par::Mutex<Vec<Overflow>>);

struct Overflow {
    section: (ObjectId, InputSectionId),
    relocation: RelocationInfo,
    what: Cow<'static, str>,
}

impl Overflows {
    #[cold]
    pub fn add(
        &self,
        section: (ObjectId, InputSectionId),
        relocation: RelocationInfo,
        what: impl Into<Cow<'static, str>>,
    ) {
        let overflow = Overflow { section, relocation, what: what.into() };
        self.0.with(|all| all.push(overflow));
    }

    /// The error for them in input order, up to `limit` (0 for all), and for
    /// `failure`, which ended the relocation of a section and of any after it.
    pub fn into_error(
        self,
        failure: Option<((ObjectId, InputSectionId), anyhow::Error)>,
        objects: &[MachoObject<'_>],
        demangle: bool,
        limit: usize,
    ) -> Option<anyhow::Error> {
        let mut overflows = self.0.into_inner();
        if let Some((last, _)) = &failure {
            // Whether a later section was relocated depends on the threads.
            overflows.retain(|overflow| overflow.section <= *last);
        }
        let failure = failure.map(|(_, error)| error);
        if overflows.is_empty() {
            return failure;
        }
        overflows.sort_by_key(|overflow| overflow.section);
        let total = overflows.len() + usize::from(failure.is_some());
        let limit = if limit == 0 { usize::MAX } else { limit };
        let mut places = Places::new(objects, demangle);
        let messages = overflows.iter().map(|overflow| overflow.message(&mut places));
        let mut messages: Vec<String> = messages.chain(failure.map(|error| format!("{error:#}"))).take(limit).collect();
        if total > limit {
            let dropped = total - limit;
            messages
                .push(format!("too many errors emitted, stopping now (use --error-limit=0 to see all {dropped} more)"));
        }
        Some(anyhow::Error::msg(messages.join("\n\n")))
    }
}

impl Overflow {
    /// The function the relocation is in, and the symbol it refers to.
    fn message(&self, places: &mut Places<'_>) -> String {
        let Self { section: (object, section), relocation, what } = self;
        let place = places.location(object.index(), section.index(), relocation.r_address as u64);
        let (object, demangle) = (&places.objects[object.index()], places.demangle);
        let target = object.symbols.get(relocation.symbolnum() as usize).filter(|_| relocation.is_extern());
        let target = target
            .map(|symbol| format!("; references {}", diagnostic_symbol(object.sym_name(symbol), demangle)))
            .unwrap_or_default();
        format!("{place}: {what} out of range{target}")
    }
}

fn dwarf_section<'a>(object: &'a MachoObject<'_>, name: &str) -> Option<&'a [u8]> {
    let section = object.sections.iter().find(|s| s.in_segment(Segment::Dwarf) && s.sectname == name)?;
    Some(object.section_bytes(section))
}

/// An object's line table. Its addresses need no relocation: the assembler
/// writes each as it is in the object.
fn rows(object: &MachoObject<'_>) -> Option<Rows> {
    let section = |name| Reader::new(dwarf_section(object, name).unwrap_or_default(), gimli::LittleEndian);
    let line = section("__debug_line");
    if line.is_empty() {
        return None;
    }
    let dwarf = gimli::Dwarf {
        debug_info: gimli::DebugInfo::from(section("__debug_info")),
        debug_abbrev: gimli::DebugAbbrev::from(section("__debug_abbrev")),
        debug_line: gimli::DebugLine::from(line),
        debug_str: gimli::DebugStr::from(section("__debug_str")),
        debug_line_str: gimli::DebugLineStr::from(section("__debug_line_str")),
        // Mach-O section names have at most 16 bytes.
        debug_str_offsets: gimli::DebugStrOffsets::from(section("__debug_str_offs")),
        ..Default::default()
    };
    let mut rows = Rows::default();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = unit.line_program.clone() else { continue };
        let mut program_rows = program.rows();
        let mut known: FxHashMap<u64, usize> = FxHashMap::default();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let line = row.line().filter(|_| !row.end_sequence());
            let source = line.and_then(|line| {
                let file = match known.get(&row.file_index()) {
                    Some(&file) => file,
                    None => {
                        rows.files.push(text(&dwarf, &unit, row.file(header)?.path_name())?);
                        known.insert(row.file_index(), rows.files.len() - 1);
                        rows.files.len() - 1
                    }
                };
                Some((file, line.get()))
            });
            rows.lines.push((row.address(), source));
        }
    }
    // At one address the last row holds: a sequence can start where another ends.
    rows.lines.sort_by_key(|&(address, source)| (address, source.is_some()));
    Some(rows)
}

fn text<'a>(
    dwarf: &gimli::Dwarf<Reader<'a>>,
    unit: &gimli::Unit<Reader<'a>>,
    value: gimli::AttributeValue<Reader<'a>>,
) -> Option<String> {
    dwarf.attr_string(unit, value).ok().map(|text| String::from_utf8_lossy(text.slice()).into_owned())
}

#[cfg(test)]
mod tests {
    use super::{Start, around};

    #[test]
    fn the_symbol_around_an_address_is_the_one_a_scan_finds() {
        let mut seed = 7u64;
        let mut next = |below: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % below
        };
        for _ in 0..500 {
            let table: Vec<Start> =
                (0..next(12) as usize).map(|index| (next(3) as usize, next(8), next(2) == 0, index)).collect();
            let mut starts = table.clone();
            starts.sort_unstable();
            for (section, address) in (0..4).flat_map(|section| (0..10).map(move |address| (section, address))) {
                let scan = (table.iter())
                    .filter(|&&(home, start, ..)| home == section && start <= address)
                    .max_by_key(|&&(_, start, external, _)| (start, external));
                assert_eq!(around(&starts, section, address), scan.map(|&(.., index)| index), "{table:?}");
            }
        }
    }
}
