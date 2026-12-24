//! Where in an object an address is, for a diagnostic: the source line or
//! file its DWARF gives, and the symbol around it.
use bald_macho_ids::{InputSectionId, ObjectId};
use bald_macho_input::MachoObject;
use bald_macho_names::diagnostic_symbol;
use bald_macho_types::{RelocationInfo, Segment};
use rustc_hash::FxHashMap;
use std::borrow::Cow;

/// A line table's rows by address in the object, `None` past a sequence's end.
type Rows = Vec<(u64, Option<String>)>;
type Reader<'a> = gimli::EndianSlice<'a, gimli::LittleEndian>;

pub struct Places<'a> {
    objects: &'a [MachoObject<'a>],
    demangle: bool,
    /// Each object's rows, read on its first mention.
    rows: FxHashMap<usize, Rows>,
}

impl<'a> Places<'a> {
    pub fn new(objects: &'a [MachoObject<'a>], demangle: bool) -> Self {
        Self { objects, demangle, rows: FxHashMap::default() }
    }

    /// `offset` in an object's section, as ld64.lld names it after
    /// `>>> referenced by `.
    pub fn reference(&mut self, object: usize, section: usize, offset: u64) -> String {
        let place = location(&self.objects[object], section, offset, self.demangle);
        match self.source(object, section, offset) {
            Some(source) => format!("{source}\n>>>               {place}"),
            None => place,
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
        let row = rows.partition_point(|&(start, _)| start <= address).checked_sub(1);
        row.and_then(|row| rows[row].1.clone()).or_else(|| {
            bald_macho_sans_debug::source_path(|name| dwarf_section(input, name)).map(|path| shown(&path, ""))
        })
    }
}

/// `file:(symbol _name+0x4)`, or the section when no symbol is around it.
pub fn location(object: &MachoObject<'_>, section: usize, offset: u64, demangle: bool) -> String {
    let input = &object.sections[section];
    let address = input.addr.wrapping_add(offset);
    // Assembler-made labels (`ltmp0`, `L...`) say less than a name beside them.
    let label = |name: &[u8]| name.starts_with(b"ltmp") || name.starts_with(b"L");
    let around = (object.symbols.iter().zip(&object.sym_sect))
        .filter(|(symbol, home)| {
            !symbol.is_stab() && symbol.is_defined_sect() && home.index() == section && symbol.n_value <= address
        })
        .map(|(symbol, _)| (symbol, object.sym_name(symbol)))
        .filter(|(_, name)| !name.is_empty() && !label(name))
        .max_by_key(|(symbol, _)| (symbol.n_value, symbol.is_ext()));
    match around {
        Some((symbol, name)) => {
            let name = diagnostic_symbol(name, demangle);
            format!("{}:(symbol {name}+{:#x})", object.name, address - symbol.n_value)
        }
        None => format!("{}:({},{}+{offset:#x})", object.name, input.segname, input.sectname),
    }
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
        let messages = overflows.iter().map(|overflow| overflow.message(objects, demangle));
        let mut messages: Vec<String> = messages.chain(failure.map(|error| format!("{error:#}"))).take(limit).collect();
        if total > limit {
            let dropped = total - limit;
            messages
                .push(format!("too many errors emitted, stopping now (use --error-limit=0 to see all {dropped} more)"));
        }
        Some(anyhow::Error::msg(messages.join("\n")))
    }
}

impl Overflow {
    /// The function the relocation is in, and the symbol it refers to.
    fn message(&self, objects: &[MachoObject<'_>], demangle: bool) -> String {
        let Self { section: (object, section), relocation, what } = self;
        let object = &objects[object.index()];
        let place = location(object, section.index(), relocation.r_address as u64, demangle);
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
    let mut rows = Vec::new();
    let mut units = dwarf.units();
    while let Ok(Some(header)) = units.next() {
        let Ok(unit) = dwarf.unit(header) else { continue };
        let Some(program) = unit.line_program.clone() else { continue };
        let mut program_rows = program.rows();
        while let Ok(Some((header, row))) = program_rows.next_row() {
            let line = row.line().filter(|_| !row.end_sequence());
            let source = line.zip(row.file(header)).and_then(|(line, file)| {
                let name = text(&dwarf, &unit, file.path_name())?;
                Some(shown(&name, &format!(":{line}")))
            });
            rows.push((row.address(), source));
        }
    }
    // At one address the last row holds: a sequence can start where another ends.
    rows.sort_by_key(|&(address, ref source)| (address, source.is_some()));
    Some(rows)
}

fn text<'a>(
    dwarf: &gimli::Dwarf<Reader<'a>>,
    unit: &gimli::Unit<Reader<'a>>,
    value: gimli::AttributeValue<Reader<'a>>,
) -> Option<String> {
    dwarf.attr_string(unit, value).ok().map(|text| String::from_utf8_lossy(text.slice()).into_owned())
}
