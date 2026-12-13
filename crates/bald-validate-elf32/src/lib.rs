//! Verify ordinary unstripped i386 executables. Use input symbol bindings,
//! input REL field bytes and complete coverage of the proposed output.
#![forbid(unsafe_code)]

mod reader;
mod rel;

use bald_validate_elf::ReadError::{Malformed, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Symbol};
use bald_validate_placement::{Error as PlacementError, Location, ordinary};
use object::elf;
use std::collections::BTreeMap;

#[derive(Default, Debug)]
pub struct Report {
    pub sections: usize,
    pub fields: usize,
    pub bytes: u64,
}

type Id = (usize, usize);
type Places = BTreeMap<Id, Location>;
type Globals<'a> = BTreeMap<&'a [u8], (u32, u8)>;

fn placement(error: PlacementError) -> Error {
    match error {
        PlacementError::Unsupported(e) => Unsupported(e),
        PlacementError::Contradiction(e) => Malformed(e),
    }
}

fn inventory(file: &Elf<'_>, object: bool) -> Result<(), Error> {
    let mut stack = false;
    for s in file.sections.iter().skip(1) {
        let allowed = match (s.name, s.kind, s.flags) {
            (b".strtab" | b".shstrtab", 3, 0) | (b".symtab", 2, 0) | (b".comment", 1, 0x30) => true,
            (b".llvm_addrsig", 0x6fff_4c03, 0x8000_0000) if object => file.sections[s.link].kind == elf::SHT_SYMTAB,
            (b".note.GNU-stack", 1, 0) if object && !stack => {
                stack = true;
                s.size == 0 && (s.link, s.info, s.entsize) == (0, 0, 0)
            }
            (name, elf::SHT_REL, 0x40) if object => {
                s.entsize == 8
                    && s.align == 4
                    && s.size.is_multiple_of(8)
                    && file.sections[s.link].kind == elf::SHT_SYMTAB
                    && file.sections.get(s.info).is_some_and(|target| {
                        target.kind == elf::SHT_PROGBITS
                            && target.flags & 2 != 0
                            && name.strip_prefix(b".rel") == Some(target.name)
                    })
            }
            (name, kind, flags) if flags & 2 != 0 => {
                let family = ordinary::family(name);
                (object || family == Some(name))
                    && (s.entsize, s.info, s.link) == (0, 0, 0)
                    && matches!(
                        (family, kind, flags),
                        (Some(b".text"), 1, 6)
                            | (Some(b".rodata"), 1, 2)
                            | (Some(b".data"), 1, 3)
                            | (Some(b".bss"), 8, 3)
                    )
            }
            _ => false,
        };
        if !allowed {
            return Err(Unsupported(format!("section {:?}", String::from_utf8_lossy(s.name))));
        }
    }
    if object && !stack {
        return Err(Unsupported("expected non-executable stack marker".into()));
    }
    Ok(())
}

fn loads(image: &Elf<'_>) -> Result<(), Error> {
    let mut stack = false;
    for p in &image.segments {
        match p.kind {
            elf::PT_PHDR if p.align == 4 => {}
            elf::PT_LOAD if p.memsz != 0 && p.align >= 4096 => {}
            elf::PT_GNU_STACK if !stack && (p.flags, p.vaddr, p.offset, p.memsz) == (6, 0, 0, 0) => stack = true,
            kind => return Err(Malformed(format!("invalid ELF32 program header {kind:#x}"))),
        }
    }
    if !stack {
        return Err("missing PT_GNU_STACK".into());
    }
    bald_validate_mapping::check32(image)
}

fn file_symbol(s: &Symbol<'_>) -> bool {
    (s.bind, s.kind, s.section, s.value, s.size) == (0, elf::STT_FILE, usize::from(elf::SHN_ABS), 0, 0)
}

fn definitions<'a>(inputs: &[Elf<'a>], image: &Elf<'_>, places: &Places) -> Result<Globals<'a>, Error> {
    let mut globals = Globals::new();
    let mut expected = Vec::new();
    for (file, obj) in inputs.iter().enumerate() {
        for s in obj.symbols.iter().skip(1).filter(|s| !file_symbol(s)) {
            if (s.section, s.bind, s.kind, s.value, s.size) == (0, 1, 0, 0, 0) && !s.name.is_empty() {
                continue;
            }
            let loc = places.get(&(file, s.section)).ok_or_else(|| Unsupported("nonordinary ELF32 symbol".into()))?;
            let source = obj.sections[s.section];
            if s.bind > 1
                || s.kind > 2
                || s.name.is_empty()
                || s.value >= source.size
                || s.size > source.size - s.value
                || s.kind == elf::STT_FUNC && (source.flags != 6 || s.size == 0)
            {
                return Err(Unsupported(format!("ELF32 symbol {:?}", String::from_utf8_lossy(s.name))));
            }
            let value = loc.address + s.value;
            if s.bind == 1
                && globals
                    .insert(s.name, (u32::try_from(value).map_err(|_| "symbol address overflow")?, s.kind))
                    .is_some()
            {
                return Err(Unsupported("multiple strong definitions".into()));
            }
            expected.push((s.name, s.bind, s.kind, loc.output, value, s.size));
        }
    }
    if inputs.iter().flat_map(|x| x.symbols.iter().skip(1)).any(|s| s.section == 0 && !globals.contains_key(s.name)) {
        return Err(Unsupported("unresolved ELF32 symbol".into()));
    }
    if globals.get(b"_start".as_slice()) != Some(&(image.entry as u32, elf::STT_FUNC)) {
        return Err("wrong ELF32 entry".into());
    }
    let mut actual = image
        .symbols
        .iter()
        .skip(1)
        .filter(|s| !file_symbol(s))
        .map(|s| (s.name, s.bind, s.kind, s.section, s.value, s.size))
        .collect::<Vec<_>>();
    expected.sort_unstable();
    actual.sort_unstable();
    if expected != actual {
        return Err("wrong ELF32 symbol binding".into());
    }
    Ok(globals)
}

/// Check a static i386 executable with default _start, ordered direct
/// objects and no GC. Reject unsupported metadata and all unknown writes.
pub fn validate_i386(objects: &[&[u8]], output: &[u8]) -> Result<Report, Error> {
    let mut inputs = Vec::new();
    for (file, bytes) in objects.iter().enumerate() {
        let obj = reader::read(bytes, true).map_err(|e| Unsupported(format!("input {file}: {e}")))?;
        inventory(&obj, true)?;
        inputs.push(obj);
    }
    let image = reader::read(output, false)?;
    inventory(&image, false)?;
    loads(&image)?;
    let sections = inputs
        .iter()
        .enumerate()
        .flat_map(|(file, obj)| {
            obj.sections
                .iter()
                .enumerate()
                .filter(|(_, s)| s.flags & 2 != 0)
                .map(move |(idx, s)| ((file, idx), s, false))
        })
        .collect();
    let layout = ordinary::Layout::from_inputs(sections, 0, false, false, false, false).map_err(placement)?;
    let places = layout.locate(&inputs, &image, false, None, |_| false).map_err(placement)?;
    let globals = definitions(&inputs, &image, &places)?;
    rel::check(&inputs, &image, &places, &globals)
}
