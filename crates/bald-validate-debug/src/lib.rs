//! GNU separate debug files for complete, unstripped x86-64 static links.
//! Runtime and debug claims are reported separately for the same immutable
//! inputs. Neither CRC equality nor a companion symbol table proves placement.
#![forbid(unsafe_code)]

mod compressed;
mod fields;
pub mod map;
pub mod projection;
mod ranges;

use bald_validate::{Error, Options};
use bald_validate_bindings::debug::is_debug;
use bald_validate_build_id::BuildId;
use bald_validate_elf::{Elf, Section};
use bald_validate_invocation::Driver;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct Coverage {
    pub runtime: bald_validate::Coverage,
    pub units: usize,
    pub line_rows: usize,
    pub functions: usize,
    pub discarded_functions: usize,
    pub inline_ranges: usize,
    pub compressed_sections: usize,
    pub debug_sections: usize,
    pub debug_fields: usize,
}

fn bad(why: &str) -> Error {
    Error::Contradiction(format!("separate debug file: {why}"))
}

fn unsupported(why: &str) -> Error {
    Error::Unsupported(format!("separate debug file: {why}"))
}

fn find<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Section<'a>, Error> {
    let mut matching = elf.sections.iter().copied().filter(|s| s.name == name);
    match (matching.next(), matching.next()) {
        (Some(s), None) => Ok(s),
        _ => Err(bad(&format!("expected one {:?}", String::from_utf8_lossy(name)))),
    }
}

// Compare the entire debuglink record, including the padding before the
// GNU CRC32. Never look up or open the name stored in the executable.
fn link(image: &Elf<'_>, name: &[u8], data: &[u8]) -> Result<(), Error> {
    if name.is_empty() || name.contains(&0) || name.contains(&b'/') || matches!(name, b"." | b"..") {
        return Err(unsupported("expected a companion basename"));
    }
    let s = find(image, b".gnu_debuglink")?;
    let Some(rest) = s.data.strip_prefix(name) else {
        return Err(bad("wrong debuglink name"));
    };
    let zeros = 4 - name.len() % 4;
    if (s.kind, s.addr, s.flags, s.align, s.entsize, s.info, s.link) != (1, 0, 0, 4, 0, 0, 0)
        || rest.len() != zeros + 4
        || rest[..zeros].iter().any(|&b| b != 0)
        || rest[zeros..] != crc32fast::hash(data).to_le_bytes()
    {
        return Err(bad("debuglink metadata, padding or checksum"));
    }
    if image.sections.iter().any(|s| s.name.starts_with(b".debug_") || s.name.starts_with(b".zdebug_")) {
        return Err(bad("DWARF left in executable"));
    }
    Ok(())
}

fn skeleton(program: &Elf<'_>, debug: &Elf<'_>) -> Result<(), Error> {
    if (debug.kind, debug.entry, debug.phoff) != (2, program.entry, program.phoff)
        || debug.segments.len() != program.segments.len()
        || !debug.relas.is_empty()
    {
        return Err(bad("inconsistent ELF header or retained relocations"));
    }
    for (a, b) in program.segments.iter().zip(&debug.segments) {
        let filesz = if a.kind == 1 && a.offset != 0 { 0 } else { a.filesz };
        if (a.kind, a.flags, a.vaddr, a.offset, a.memsz, a.align, filesz)
            != (b.kind, b.flags, b.vaddr, b.offset, b.memsz, b.align, b.filesz)
        {
            return Err(bad("inconsistent segment projection"));
        }
    }
    let mut seen = BTreeSet::new();
    for (i, s) in debug.sections.iter().enumerate().skip(1) {
        if !seen.insert(s.name) {
            return Err(bad("duplicate companion section"));
        }
        if is_debug(s) || s.name == b".shstrtab" && s.kind == 3 && s.flags == 0 {
            continue;
        }
        let main = find(program, s.name)?;
        if main.flags & 2 != 0 {
            let payload = if main.name == b".note.gnu.build-id" {
                s.kind == 7 && s.offset == main.offset && s.data == main.data
            } else {
                s.kind == 8 && s.data.is_empty()
            };
            if !payload
                || program.sections.get(i).is_none_or(|a| a.name != s.name)
                || (main.flags, main.addr, main.size, main.align, main.entsize)
                    != (s.flags, s.addr, s.size, s.align, s.entsize)
                || (s.link, s.info) != (0, 0)
            {
                return Err(bad("inconsistent allocated section mirror"));
            }
        } else if !matches!(s.name, b".comment" | b".symtab" | b".strtab")
            || debug.sections[s.link].name != program.sections[main.link].name
            || (s.kind, s.flags, s.addr, s.entsize, s.info, s.align, s.data)
                != (main.kind, main.flags, main.addr, main.entsize, main.info, main.align, main.data)
        {
            return Err(bad("unexpected companion section or changed symbol table"));
        }
    }
    if program.sections.iter().skip(1).any(|s| s.name != b".gnu_debuglink" && !seen.contains(s.name)) {
        return Err(bad("missing companion section"));
    }
    Ok(())
}

struct Function<'a> {
    name: &'a [u8],
    start: u64,
    end: u64,
}
type Functions<'a> = BTreeMap<usize, Function<'a>>;

// This profile requires one strong named function per nonempty executable
// input section. The ordinary validator already proved these symbol values.
fn functions<'a>(obj: &Elf<'a>, image: &Elf<'_>, gc: bool) -> Result<Functions<'a>, Error> {
    let mut functions = BTreeMap::new();
    let mut names = BTreeSet::new();
    for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 6 == 6 && s.size != 0) {
        let mut candidates = obj.symbols.iter().filter(|sym| sym.section == index && sym.kind == 2);
        let Some(sym) = candidates.next() else {
            return Err(unsupported("unnamed code section"));
        };
        if candidates.next().is_some()
            || sym.name.is_empty()
            || !names.insert(sym.name)
            || (sym.bind, sym.vis, sym.value, sym.size) != (1, 0, 0, s.size)
        {
            return Err(unsupported("expected a unique strong whole function"));
        }
        let mut records = image.symbols.iter().filter(|out| out.bind == 1 && out.name == sym.name);
        let Some(out) = records.next() else {
            // The native checker has proved both the GC live set and exact
            // symbol inventory. Bald zeros every discarded code reference.
            if !gc {
                return Err(bad("missing live function"));
            }
            functions.insert(index, Function { name: sym.name, start: 0, end: s.size });
            continue;
        };
        if records.next().is_some()
            || out.value == 0
            || out.kind != 2
            || out.size != s.size
            || !image.sections.get(out.section).is_some_and(|section| section.name == b".text")
        {
            return Err(bad("ambiguous live function"));
        }
        let end = out.value.checked_add(s.size).ok_or_else(|| bad("code address overflow"))?;
        functions.insert(index, Function { name: sym.name, start: out.value, end });
    }
    if functions.is_empty() {
        return Err(unsupported("expected code in every object"));
    }
    Ok(functions)
}

/// Validate a fresh GNU-mode static link with default placement, no section
/// GC, no build ID, and a requested separate debug file. The basename comes
/// from the trusted request. Inputs are ordered, direct compiler objects.
pub fn verify_split(inputs: &[&[u8]], program: &[u8], name: &[u8], companion: &[u8]) -> Result<Coverage, Error> {
    verify_split_with(inputs, program, name, companion, BuildId::default(), None)
}

/// Require the requested GNU build ID and, when supplied, a complete
/// map for these same inputs. A content ID covers the pre-split image.
pub fn verify_split_with(
    inputs: &[&[u8]],
    program: &[u8],
    name: &[u8],
    companion: &[u8],
    request: BuildId,
    map: Option<map::Map<'_>>,
) -> Result<Coverage, Error> {
    verify(inputs, program, name, companion, Request { build_id: request, map, ..Default::default() })
}

#[derive(Default)]
pub struct Request<'a> {
    pub build_id: BuildId,
    pub map: Option<map::Map<'a>>,
    pub gc_sections: bool,
    /// Trusted compiler outputs keyed by the skeleton unit's DWO name.
    /// No path from debug information is opened by the validator.
    pub dwo: BTreeMap<&'a [u8], &'a [u8]>,
}

pub fn verify(
    inputs: &[&[u8]],
    program: &[u8],
    name: &[u8],
    companion: &[u8],
    request: Request<'_>,
) -> Result<Coverage, Error> {
    let Request { build_id, map, gc_sections, dwo } = request;
    let image = bald_validate_elf::parse(program).map_err(|why| bad(&why.to_string()))?;
    link(&image, name, companion)?;
    let mut debug = bald_validate_elf::parse_companion(companion).map_err(|why| bad(&why.to_string()))?;
    let mut expanded = Vec::new();
    let budget = inputs
        .iter()
        .try_fold(0u64, |n, b| n.checked_add(b.len() as u64))
        .ok_or_else(|| unsupported("inputs too large"))?;
    let compressed_sections = compressed::expand(&mut debug, &mut expanded, budget)?;
    skeleton(&image, &debug)?;
    if map.is_some() && (gc_sections || compressed_sections != 0) {
        return Err(unsupported("map with compressed or collected DWARF"));
    }
    // The build ID covers on-disk payloads before the split, including
    // compression headers. Project from that original representation.
    let build_id = if compressed_sections != 0 && build_id != BuildId::default() {
        let raw = bald_validate_elf::parse_companion(companion).map_err(|why| bad(&why.to_string()))?;
        projection::verified_id(build_id, program, &image, companion, &raw)?
    } else {
        projection::verified_id(build_id, program, &image, companion, &debug)?
    };
    let options = Options { driver: Some(Driver::Gnu), build_id, gc_sections, ..Options::default() };
    let runtime = bald_validate::validate(&options, inputs, program)?;
    let objects = inputs
        .iter()
        .map(|b| bald_validate_elf::parse(b).map_err(|e| unsupported(&e.to_string())))
        .collect::<Result<Vec<_>, _>>()?;
    let code = objects.iter().map(|obj| functions(obj, &image, gc_sections)).collect::<Result<Vec<_>, _>>()?;
    let (debug_sections, debug_fields) = fields::check(&objects, &debug, &code)?;
    if (debug_sections, debug_fields) != (runtime.excluded_debug.sections, runtime.excluded_debug.fields) {
        return Err(bad("unaccounted input DWARF"));
    }
    let (line_rows, inline_ranges) = ranges::check(&objects, &debug, &code, dwo)?;
    let discarded_functions = code.iter().flat_map(|m| m.values()).filter(|f| f.start == 0).count();
    if let Some(map) = map {
        map::check(map, &image, &debug, &objects, &code)?;
    }
    Ok(Coverage {
        runtime,
        units: objects.len(),
        line_rows,
        functions: code.iter().map(BTreeMap::len).sum::<usize>() - discarded_functions,
        discarded_functions,
        inline_ranges,
        compressed_sections,
        debug_sections,
        debug_fields,
    })
}
