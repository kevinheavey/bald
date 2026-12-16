//! GNU separate debug files for complete x86-64 static, PIE and shared links.
//! Runtime and debug claims are reported separately for the same immutable
//! inputs. Neither CRC equality nor a companion symbol table proves placement.
#![forbid(unsafe_code)]

mod fields;
pub mod map;
pub mod projection;
mod ranges;

use bald_validate::{Error, Options};
use bald_validate_bindings::debug::is_debug;
use bald_validate_build_id::BuildId;
use bald_validate_elf::{Elf, Section};
use bald_validate_invocation::{Driver, Invocation};
use sha2::{Digest, Sha256};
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
    if (debug.kind, debug.entry, debug.phoff) != (program.kind, program.entry, program.phoff)
        || debug.segments.len() != program.segments.len()
        || !debug.relas.is_empty()
    {
        return Err(bad("inconsistent ELF header or retained relocations"));
    }
    for (a, b) in program.segments.iter().zip(&debug.segments) {
        let filesz = match (program.kind, a.offset) {
            (3, 0) if a.kind == 1 => program.phoff + 56 * program.segments.len() as u64,
            (3, _) => 0,
            (_, offset) if a.kind == 1 && offset != 0 => 0,
            _ => a.filesz,
        };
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
                || (s.link, s.info) != (main.link, main.info)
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
struct Code<'a> {
    start: u64,
    end: u64,
    functions: Vec<Function<'a>>,
}
type Functions<'a> = BTreeMap<usize, Code<'a>>;

// DWARF line sequences and CU ranges can span multiple functions and
// padding. Recover the extent of the input section separately from the
// named DIE ranges. Every live function must agree on one placement.
fn functions<'a>(obj: &Elf<'a>, image: &Elf<'_>, gc: bool) -> Result<Functions<'a>, Error> {
    let mut code = BTreeMap::new();
    let mut names = BTreeSet::new();
    for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 6 == 6 && s.size != 0) {
        let mut members = obj.symbols.iter().filter(|sym| sym.section == index && sym.kind == 2).collect::<Vec<_>>();
        members.sort_unstable_by_key(|sym| sym.value);
        let mut pos = 0;
        let mut functions = Vec::new();
        let mut base = None;
        for sym in members {
            if sym.name.is_empty()
                || !names.insert(sym.name)
                || sym.vis != 0
                || sym.bind > 1
                || sym.value < pos
                || sym.size == 0
                || sym.value.checked_add(sym.size).is_none_or(|end| end > s.size)
            {
                return Err(unsupported("expected distinct nonoverlapping functions"));
            }
            pos = sym.value + sym.size;
            let mut records = image.symbols.iter().filter(|out| out.bind == sym.bind && out.name == sym.name);
            let (at, start) = if let Some(out) = records.next() {
                if records.next().is_some()
                    || out.kind != 2
                    || out.size != sym.size
                    || !image.sections.get(out.section).is_some_and(|section| section.name == b".text")
                {
                    return Err(bad("ambiguous live function"));
                }
                if out.value <= sym.value {
                    return Err(bad("invalid function address"));
                }
                (out.value - sym.value, out.value)
            } else if gc && sym.bind == 1 {
                (0, 0)
            } else {
                return Err(bad("missing live function"));
            };
            if base.replace(at).is_some_and(|old| old != at) {
                return Err(bad("inconsistent code placement"));
            }
            let end = start.checked_add(sym.size).ok_or_else(|| bad("code address overflow"))?;
            functions.push(Function { name: sym.name, start, end });
        }
        let start = base.ok_or_else(|| unsupported("unnamed code section"))?;
        let end = start.checked_add(s.size).ok_or_else(|| bad("code address overflow"))?;
        code.insert(index, Code { start, end, functions });
    }
    if code.is_empty() {
        return Err(unsupported("expected code in every object"));
    }
    Ok(code)
}

/// Fresh GNU static link with default placement and ordered direct objects.
pub fn verify_split(inputs: &[&[u8]], program: &[u8], name: &[u8], companion: &[u8]) -> Result<Coverage, Error> {
    verify_split_with(inputs, program, name, companion, BuildId::default(), None)
}

/// Check the requested pre-split build ID and optional map.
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

#[derive(Clone, Default)]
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
    let Request { build_id, map, gc_sections, .. } = request;
    let image = bald_validate_elf::parse(program).map_err(|why| bad(&why.to_string()))?;
    link(&image, name, companion)?;
    let mut debug = bald_validate_elf::parse_companion(companion).map_err(|why| bad(&why.to_string()))?;
    let mut expanded = Vec::new();
    let budget = inputs
        .iter()
        .try_fold(0u64, |n, b| n.checked_add(b.len() as u64))
        .ok_or_else(|| unsupported("inputs too large"))?;
    let compressed_sections = bald_validate_compression::codec::expand(
        &mut debug.sections,
        &mut expanded,
        budget,
        8,
        bald_validate_compression::codec::Codec::Zlib,
    )
    .map_err(|why| bad(&why.to_string()))?;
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
    dwarf(inputs, &image, &debug, runtime, request, compressed_sections)
}

/// Check a standalone GNU PIE or DSO and optional later stripped package.
pub fn verify_dynamic(
    cmd: &Invocation,
    program: &[u8],
    name: &[u8],
    companion: &[u8],
    stripped: Option<&[u8]>,
) -> Result<Coverage, Error> {
    if cmd.driver != Driver::Gnu
        || !(cmd.pie || cmd.shared)
        || cmd.uses_dsos()
        || cmd.stripped
        || cmd.build_id != BuildId::default()
        || cmd.icf.is_some()
        || cmd.incremental
    {
        return Err(unsupported("expected a standalone GNU dynamic link without a build ID"));
    }
    let inputs = cmd.inputs.iter().map(|f| f.bytes.as_ref()).collect::<Vec<_>>();
    let image = bald_validate_elf::parse_pie(program).map_err(|e| bad(&e.to_string()))?;
    let debug = bald_validate_elf::parse_pie(companion).map_err(|e| bad(&e.to_string()))?;
    link(&image, name, companion)?;
    skeleton(&image, &debug)?;
    let mut runtime = bald_validate::validate_invocation(cmd, program)?;
    if let Some(bytes) = stripped {
        let mut package = cmd.clone();
        package.stripped = true;
        runtime = bald_validate::validate_invocation(&package, bytes)?;
        let final_image = bald_validate_elf::parse_pie(bytes).map_err(|e| bad(&e.to_string()))?;
        link(&final_image, name, companion)?;
        for s in image.sections.iter().filter(|s| s.flags & 2 != 0) {
            let other = find(&final_image, s.name)?;
            if (s.addr, s.size, s.data) != (other.addr, other.size, other.data) {
                return Err(bad("stripped image changed a loaded section"));
            }
        }
    }
    dwarf(&inputs, &image, &debug, runtime, Request { gc_sections: cmd.gc_sections, ..Default::default() }, 0)
}

fn dwarf(
    inputs: &[&[u8]],
    image: &Elf<'_>,
    debug: &Elf<'_>,
    runtime: bald_validate::Coverage,
    request: Request<'_>,
    compressed_sections: usize,
) -> Result<Coverage, Error> {
    let Request { gc_sections, map, dwo, .. } = request;
    let objects = inputs
        .iter()
        .map(|b| bald_validate_elf::parse(b).map_err(|e| unsupported(&e.to_string())))
        .collect::<Result<Vec<_>, _>>()?;
    let code = objects.iter().map(|obj| functions(obj, image, gc_sections)).collect::<Result<Vec<_>, _>>()?;
    let (debug_sections, debug_fields) = fields::check(&objects, debug, &code)?;
    if (debug_sections, debug_fields) != (runtime.excluded_debug.sections, runtime.excluded_debug.fields) {
        return Err(bad("unaccounted input DWARF"));
    }
    let (line_rows, inline_ranges) = ranges::check(&objects, debug, &code, dwo)?;
    let members = code.iter().flat_map(|m| m.values()).flat_map(|s| &s.functions);
    let discarded_functions = members.clone().filter(|f| f.start == 0).count();
    if let Some(map) = map {
        map::check(map, image, debug, &objects, &code)?;
    }
    Ok(Coverage {
        runtime,
        units: objects.len(),
        line_rows,
        functions: members.count() - discarded_functions,
        discarded_functions,
        inline_ranges,
        compressed_sections,
        debug_sections,
        debug_fields,
    })
}

/// Retain independently at compiler completion, before linking.
#[derive(Debug)]
pub struct CompilerPins {
    pub objects: Vec<[u8; 32]>,
    pub units: BTreeMap<Vec<u8>, [u8; 32]>,
}

#[derive(Debug)]
pub enum PinnedError {
    Evidence(&'static str),
    Link(Error),
}

impl CompilerPins {
    pub fn record(inputs: &[&[u8]], request: &Request<'_>) -> Self {
        Self {
            objects: inputs.iter().map(|data| Sha256::digest(data).into()).collect(),
            units: request.dwo.iter().map(|(name, data)| (name.to_vec(), Sha256::digest(data).into())).collect(),
        }
    }

    pub fn verify(
        &self,
        inputs: &[&[u8]],
        program: &[u8],
        name: &[u8],
        companion: &[u8],
        request: Request<'_>,
    ) -> Result<Coverage, PinnedError> {
        let actual = Self::record(inputs, &request);
        if actual.objects != self.objects {
            return Err(PinnedError::Evidence("changed compiler object"));
        }
        for (name, expected) in &self.units {
            let digest = actual.units.get(name).ok_or(PinnedError::Evidence("missing compiler DWO"))?;
            if digest != expected {
                return Err(PinnedError::Evidence("changed compiler DWO"));
            }
        }
        if actual.units.len() != self.units.len() {
            return Err(PinnedError::Evidence("unrecorded compiler DWO"));
        }
        verify(inputs, program, name, companion, request).map_err(PinnedError::Link)
    }
}
