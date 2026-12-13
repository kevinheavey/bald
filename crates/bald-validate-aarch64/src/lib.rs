//! Independent AArch64 ELF64 direct-object validator. The inputs establish
//! every ordinary section extent and definition. Neither a linker map nor
//! the executable's symbol table chooses a relocation target.
#![forbid(unsafe_code)]

mod fields;
mod got;
mod properties;
mod veneer;

use veneer::Tail;

use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Rela, Symbol, parse_aarch64};
use bald_validate_placement::{Error as Placement, Location, ordinary};
use object::elf;
use std::collections::BTreeMap;

#[derive(Debug)]
pub struct Report {
    pub sections: usize,
    pub fields: usize,
    pub bytes: u64,
    pub globals: usize,
    pub veneers: usize,
    pub relaxations: usize,
    pub got_slots: usize,
}

type Id = (usize, usize);
type Locations = BTreeMap<Id, Location>;

fn placement(error: Placement) -> Error {
    match error {
        Placement::Contradiction(s) => Contradiction(s),
        Placement::Unsupported(s) => Unsupported(s),
    }
}

// Input metadata cannot introduce additional addressable storage. In
// particular, no relocation table may target metadata or uninitialized data.
fn inventory(file: &Elf<'_>, input: bool) -> Result<(), Error> {
    let mut stack = false;
    for s in file.sections.iter().skip(1) {
        if s.name == b".note.gnu.property" || !input && matches!(s.name, b".got" | b".relro_padding") {
            continue;
        }
        if s.flags & 2 != 0 {
            let code = s.flags == 6;
            if !matches!(
                (ordinary::family(s.name), s.kind, s.flags),
                (Some(b".text" | b".fini"), 1, 6)
                    | (Some(b".rodata"), 1, 2)
                    | (Some(b".data"), 1, 3)
                    | (Some(b".bss"), 8, 3)
            ) || (s.entsize, s.info, s.link) != (0, 0, 0)
                || code && (s.align < 4 || !s.size.is_multiple_of(4))
                || input && s.addr != 0
            {
                return Err(Unsupported(format!("section {:?}", String::from_utf8_lossy(s.name))));
            }
            continue;
        }
        let allowed = match (s.name, s.kind, s.flags) {
            (b".strtab" | b".shstrtab", 3, 0) | (b".symtab", 2, 0) | (b".comment", 1, 0x30) => true,
            (b".llvm_addrsig", 0x6fff_4c03, 0x8000_0000) => input,
            (b".note.GNU-stack", 1, 0) if input && !stack => {
                stack = true;
                s.size == 0 && (s.entsize, s.info, s.link) == (0, 0, 0)
            }
            (name, 4, 0x40) if input => file.sections.get(s.info).is_some_and(|target| {
                target.flags & 2 != 0 && target.kind == 1 && name.strip_prefix(b".rela") == Some(target.name)
            }),
            _ => false,
        };
        if s.addr != 0 || !allowed {
            return Err(Unsupported(format!("metadata {:?}", String::from_utf8_lossy(s.name))));
        }
    }
    if input && (!stack || file.kind != 1 || file.entry != 0 || !file.segments.is_empty()) {
        return Err(Unsupported("expected ET_REL with a non-executable stack marker".into()));
    }
    Ok(())
}

fn loads(image: &Elf<'_>, output: &[u8], reserved: bool) -> Result<(), Error> {
    bald_validate_mapping::check_aarch64(image)?;
    // Require mappings safe at all Linux page sizes through 64 KiB.
    // The architectural ADRP page size is always 4 KiB.
    let mut stack = false;
    let mut end = 0;
    let mut headers = image.segments.as_slice();
    if reserved {
        // The incremental image reserves four all-zero program headers.
        let active = headers.len().checked_sub(4).ok_or("short incremental header table")?;
        let start = image.phoff as usize + active * 56;
        if output.get(start..start + 4 * 56) != Some(&[0; 4 * 56]) {
            return Err("wrong reserved program headers".into());
        }
        headers = &headers[..active];
    }
    for p in headers {
        match p.kind {
            elf::PT_PHDR | elf::PT_NOTE | elf::PT_GNU_PROPERTY => {}
            elf::PT_GNU_RELRO if p.align == 1 => {}
            elf::PT_LOAD => {
                if p.align < 65536 || p.vaddr / 65536 < end || p.memsz == 0 {
                    return Err(Contradiction("invalid AArch64 load pages".into()));
                }
                end = (p.vaddr + p.memsz).div_ceil(65536);
            }
            elf::PT_GNU_STACK if !stack && (p.flags, p.offset, p.vaddr, p.filesz, p.memsz) == (6, 0, 0, 0, 0) => {
                stack = true;
            }
            kind => return Err(Contradiction(format!("unexpected AArch64 program header {kind:#x}"))),
        }
    }
    if !stack {
        return Err(Contradiction("missing PT_GNU_STACK".into()));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Definition {
    output: usize,
    address: u64,
    kind: u8,
    size: u64,
}
type Globals<'a> = BTreeMap<&'a [u8], Definition>;

fn metadata(elf: &Elf<'_>, s: &Symbol<'_>) -> bool {
    s.bind == 0
        && s.vis == 0
        && s.size == 0
        && (s.kind == 4 && s.section == 0xfff1 && s.value == 0
            || s.kind == 0
                && s.name.starts_with(b"$d")
                && elf.sections.get(s.section).is_some_and(|x| matches!(x.name, b".comment" | b".note.gnu.property")))
}

fn definitions<'a>(
    inputs: &[Elf<'a>],
    image: &Elf<'_>,
    places: &Locations,
    tail: &Tail<'_>,
) -> Result<Globals<'a>, Error> {
    let mut globals = Globals::new();
    let mut expected = Vec::new();
    for (file, input) in inputs.iter().enumerate() {
        for s in input.symbols.iter().skip(1) {
            if metadata(input, s) {
                continue;
            }
            if s.section == 0 && (s.bind, s.kind, s.vis, s.size, s.value) == (1, 0, 0, 0, 0) && !s.name.is_empty() {
                continue;
            }
            let Some(loc) = places.get(&(file, s.section)) else {
                return Err(Unsupported("symbol without an ordinary definition".into()));
            };
            let section = input.sections[s.section];
            if s.bind > 1
                || s.kind > 2
                || s.vis != 0
                || s.name.is_empty()
                || s.value >= section.size
                || s.size > section.size - s.value
                || s.kind == 2
                    && (section.flags != 6 || !s.value.is_multiple_of(4) || s.size == 0 || !s.size.is_multiple_of(4))
            {
                return Err(Unsupported(format!("symbol {:?}", String::from_utf8_lossy(s.name))));
            }
            let def = Definition { output: loc.output, address: loc.address + s.value, kind: s.kind, size: s.size };
            if s.bind == 1 && globals.insert(s.name, def).is_some() {
                return Err(Unsupported("multiply defined global".into()));
            }
            expected.push((s.name, s.bind, s.vis, def));
        }
    }
    if inputs.iter().flat_map(|x| x.symbols.iter().skip(1)).any(|s| s.section == 0 && !globals.contains_key(s.name)) {
        return Err(Unsupported("unresolved global".into()));
    }
    let entry = globals
        .get(b"_start".as_slice())
        .filter(|d| d.kind == 2)
        .ok_or_else(|| Unsupported("expected _start function".into()))?;
    if image.entry != entry.address {
        return Err(Contradiction("wrong entry address".into()));
    }
    let mut actual = image
        .symbols
        .iter()
        .skip(1)
        .filter(|s| !metadata(image, s) && !tail.owns(s))
        .map(|s| {
            (s.name, s.bind, s.vis, Definition { output: s.section, address: s.value, kind: s.kind, size: s.size })
        })
        .collect::<Vec<_>>();
    expected.sort_unstable();
    actual.sort_unstable();
    if expected != actual {
        return Err(Contradiction("wrong allocated symbols".into()));
    }
    Ok(globals)
}

struct Generated<'a> {
    tail: Tail<'a>,
    got: got::Table,
}

fn contributions<'a>(
    inputs: &[Elf<'a>],
    image: &Elf<'_>,
    places: &Locations,
    globals: &Globals<'_>,
    mut generated: Generated<'a>,
    reserved: bool,
) -> Result<Report, Error> {
    let mut report =
        Report { sections: 0, fields: 0, bytes: 0, globals: globals.len(), veneers: 0, relaxations: 0, got_slots: 0 };
    let mut cursors = vec![0; image.sections.len()];
    let mut relas = BTreeMap::<Id, Vec<Rela>>::new();
    for (file, input) in inputs.iter().enumerate() {
        for &r in &input.relas {
            relas.entry((file, r.section)).or_default().push(r);
        }
    }
    for (&id @ (file, index), &loc) in places {
        let input = &inputs[file];
        let source = input.sections[index];
        let dest = image.sections[loc.output];
        if source.kind == elf::SHT_PROGBITS {
            let start = (loc.address - dest.addr) as usize;
            let end = start + source.data.len();
            let gap = &dest.data[cursors[loc.output]..start];
            if !gap.iter().all(|&b| b == 0)
                && !(!reserved && source.flags == 6 && gap.chunks(4).all(|b| b == [0x1f, 0x20, 0x03, 0xd5]))
            {
                return Err(Contradiction(format!("invalid alignment padding before {id:?}")));
            }
            cursors[loc.output] = end;
            let mut rows = relas.remove(&id).unwrap_or_default();
            rows.sort_unstable_by_key(|r| r.offset);
            report.relaxations +=
                fields::check(input, source, loc.address, &dest.data[start..end], &rows, globals, &mut generated)?;
            report.fields += rows.len();
        }
        if source.size != 0 {
            report.sections += 1;
            report.bytes += source.size;
        }
    }
    if !relas.is_empty() {
        return Err(Unsupported("unconsumed relocations".into()));
    }
    if reserved {
        let (index, text) =
            image.sections.iter().enumerate().find(|(_, s)| s.name == b".text").ok_or("missing .text")?;
        if text.data[cursors[index]..].iter().any(|&b| b != 0) {
            return Err("nonzero final text reservation".into());
        }
    }
    report.veneers = generated.tail.finish(image)?;
    report.got_slots = generated.got.finish()?;
    Ok(report)
}

/// Check a static, unstripped _start executable from ordered direct objects.
/// The caller supplies the complete inputs, without GC, relaxation options,
/// archives, a linker script, or a request for particular virtual addresses.
pub fn validate(objects: &[&[u8]], output: &[u8]) -> Result<Report, Error> {
    validate_at(objects, output, &[])
}

/// Enforce --no-relax as well as normal direct-object checks.
pub fn validate_unrelaxed(objects: &[&[u8]], output: &[u8]) -> Result<Report, Error> {
    let report = validate(objects, output)?;
    if report.relaxations != 0 {
        return Err("unexpected relaxation with --no-relax".into());
    }
    Ok(report)
}

/// Also check explicit virtual addresses from --section-start. Each
/// supplied name must denote one ordinary output section.
pub fn validate_at(objects: &[&[u8]], output: &[u8], starts: &[(&[u8], u64)]) -> Result<Report, Error> {
    check(objects, output, starts, false)
}

/// Check a fixed-slot incremental executable with zeroed unused space.
/// No cache state, prior outputs or linker placement claims are needed.
pub fn validate_reserved(objects: &[&[u8]], output: &[u8]) -> Result<Report, Error> {
    check(objects, output, &[], true)
}

fn check(objects: &[&[u8]], output: &[u8], starts: &[(&[u8], u64)], reserved: bool) -> Result<Report, Error> {
    let mut inputs = Vec::new();
    for (file, bytes) in objects.iter().enumerate() {
        let input = parse_aarch64(bytes).map_err(|e| Unsupported(format!("input {file}: {e}")))?;
        inventory(&input, true)?;
        inputs.push(input);
    }
    let mut image = parse_aarch64(output)?;
    inventory(&image, false)?;
    properties::check(&inputs, &image)?;
    loads(&image, output, reserved)?;
    let got = got::Table::read(&image, output)?;
    let mut names = std::collections::BTreeSet::new();
    for &(name, address) in starts {
        if !names.insert(name) || !matches!(name, b".text" | b".rodata" | b".data" | b".bss" | b".fini") {
            return Err(Unsupported("invalid or duplicate section-start request".into()));
        }
        if !image.sections.iter().any(|s| s.name == name && s.addr == address && s.size != 0) {
            return Err(Contradiction(format!("expected {:?} at {address:#x}", String::from_utf8_lossy(name))));
        }
    }
    let sections = inputs
        .iter()
        .enumerate()
        .flat_map(|(file, obj)| {
            obj.sections
                .iter()
                .enumerate()
                .filter(|(_, s)| s.flags & 2 != 0 && s.name != b".note.gnu.property")
                .map(move |(idx, s)| ((file, idx), s, false))
        })
        .collect();
    let layout = ordinary::Layout::from_inputs(sections, 0, false, false, false, reserved).map_err(placement)?;
    if reserved && image.sections.iter().any(|s| s.name == b".text" && s.size != layout.text_size()) {
        return Err("wrong incremental text capacity".into());
    }
    let tail = Tail::split(&mut image, layout.text_size())?;
    let places = layout
        .locate(&inputs, &image, false, None, |name| matches!(name, b".got" | b".relro_padding"))
        .map_err(placement)?;
    let globals = definitions(&inputs, &image, &places, &tail)?;
    contributions(&inputs, &image, &places, &globals, Generated { tail, got }, reserved)
}
