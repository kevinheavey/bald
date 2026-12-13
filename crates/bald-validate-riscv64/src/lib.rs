//! Verify ordinary RV64IM or RV64IMC static links from ordered direct objects. Walk
//! the linked bytes once to discover permitted shrinkage, then translate
//! symbol ranges and check the recorded targets using only input bindings.
#![forbid(unsafe_code)]

mod attributes;
mod compressed;
mod fields;
mod symbols;

use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Rela, Section, parse_riscv64};
use fields::{Edits, Evidence};
use object::elf;
use std::collections::BTreeMap;

#[derive(Default, Debug)]
pub struct Report {
    pub sections: usize,
    pub fields: usize,
    pub calls_shortened: usize,
    pub alignments: usize,
    pub removed_bytes: u64,
    pub bytes: u64,
}

struct Placement {
    section: usize,
    address: u64,
    edits: Edits,
}

type Id = (usize, usize);
type Places = BTreeMap<Id, Placement>;

fn ordinary(s: &Section<'_>, unit: u64) -> bool {
    matches!((s.name, s.kind, s.flags), (b".text", 1, 6) | (b".rodata", 1, 2) | (b".data", 1, 3) | (b".bss", 8, 3))
        && (s.entsize, s.info, s.link) == (0, 0, 0)
        && (s.flags != 6 || s.align >= unit && s.size.is_multiple_of(unit))
}

fn inventory(input: &Elf<'_>, object: bool, unit: u64) -> Result<(), Error> {
    let mut stack = false;
    for s in input.sections.iter().skip(1) {
        if s.flags & 2 != 0 {
            if !ordinary(s, unit) || object && s.addr != 0 {
                return Err(Unsupported(format!("section {:?}", String::from_utf8_lossy(s.name))));
            }
            continue;
        }
        let allowed = match (s.name, s.kind, s.flags) {
            (b".strtab" | b".shstrtab", 3, 0)
            | (b".symtab", 2, 0)
            | (b".comment", 1, 0x30)
            | (b".riscv.attributes", elf::SHT_RISCV_ATTRIBUTES, 0) => true,
            (b".llvm_addrsig", 0x6fff_4c03, 0x8000_0000) => object,
            (b".note.GNU-stack", 1, 0) if object && !stack => {
                stack = true;
                s.size == 0 && (s.entsize, s.info, s.link) == (0, 0, 0)
            }
            (name, 4, 0x40) if object => input.sections.get(s.info).is_some_and(|target| {
                target.flags & 2 != 0 && target.kind == 1 && name.strip_prefix(b".rela") == Some(target.name)
            }),
            _ => false,
        };
        if s.addr != 0 || !allowed {
            return Err(Unsupported(format!("metadata {:?}", String::from_utf8_lossy(s.name))));
        }
    }
    if object && (!stack || input.kind != 1 || input.entry != 0 || !input.segments.is_empty()) {
        return Err(Unsupported("expected ET_REL with a non-executable stack marker".into()));
    }
    Ok(())
}

fn loads(inputs: &[Elf<'_>], image: &mut Elf<'_>, compressed: bool, reserved: Option<&[u8]>) -> Result<(), Error> {
    let index = attributes::check(inputs, image, compressed)?;
    let mut stack = false;
    let headers = match reserved {
        Some(output) => bald_validate_mapping::without_reserved(image, output)?,
        None => &image.segments,
    };
    for (i, p) in headers.iter().enumerate() {
        match p.kind {
            elf::PT_PHDR | elf::PT_LOAD => {}
            elf::PT_RISCV_ATTRIBUTES if i == index => {}
            elf::PT_GNU_STACK if !stack && (p.flags, p.offset, p.vaddr, p.filesz, p.memsz) == (6, 0, 0, 0, 0) => {
                stack = true
            }
            kind => return Err(Contradiction(format!("unexpected RV64 program header {kind:#x}"))),
        }
    }
    if !stack {
        return Err("missing PT_GNU_STACK".into());
    }
    // The target-specific record has been verified. Leave its slot in
    // place so the independent load check sees the entire header extent.
    image.segments[index].kind = elf::PT_NULL;
    bald_validate_mapping::check(image, None, None, None)
}

/// Validate an unstripped RV64IM or RV64IMC executable with _start and no GC.
/// Set no_relax for --no-relax. R_RISCV_ALIGN applies in either mode.
pub fn validate(objects: &[&[u8]], output: &[u8], no_relax: bool) -> Result<Report, Error> {
    check(objects, output, no_relax, false)
}

/// In the incremental profile the text slots are sized *after* relaxation.
/// Require all unused space and all four unused headers to be zero.
pub fn validate_reserved(objects: &[&[u8]], output: &[u8], no_relax: bool) -> Result<Report, Error> {
    check(objects, output, no_relax, true)
}

fn check(objects: &[&[u8]], output: &[u8], no_relax: bool, reserved: bool) -> Result<Report, Error> {
    let mut inputs = Vec::new();
    // parse_riscv64 admits no flag bits other than EF_RISCV_RVC.
    let compressed = objects.first().and_then(|b| b.get(48)) == Some(&1);
    let unit = if compressed { 2 } else { 4 };
    for (i, data) in objects.iter().enumerate() {
        let input = parse_riscv64(data).map_err(|why| Unsupported(format!("input {i}: {why}")))?;
        if (data[48] == 1) != compressed {
            return Err(Unsupported("mixed RV64IM and RV64IMC".into()));
        }
        inventory(&input, true, unit)?;
        inputs.push(input);
    }
    let mut image = parse_riscv64(output)?;
    if (output[48] == 1) != compressed {
        return Err("wrong RVC flag".into());
    }
    inventory(&image, false, unit)?;
    loads(&inputs, &mut image, compressed, reserved.then_some(output))?;

    let mut outputs = BTreeMap::new();
    for (idx, s) in image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
        if outputs.insert(s.name, (idx, 0u64)).is_some() {
            return Err("duplicate output section".into());
        }
    }
    let mut evidence = Evidence::new(no_relax, compressed);
    let mut places = Places::new();
    for (file, input) in inputs.iter().enumerate() {
        let mut rows = BTreeMap::<usize, Vec<Rela>>::new();
        for &r in &input.relas {
            rows.entry(r.section).or_default().push(r);
        }
        for (index, s) in input.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0 && s.size != 0) {
            let (idx, cursor) = outputs.get_mut(s.name).ok_or("missing output section")?;
            let dest = image.sections[*idx];
            let align = s.align.max(1);
            let start = cursor.checked_next_multiple_of(align).ok_or("alignment overflow")?;
            if start > dest.size || !(dest.addr + start).is_multiple_of(align) {
                return Err("missing or misaligned contribution".into());
            }
            let address = dest.addr + start;
            let edits = if s.kind == elf::SHT_NOBITS {
                Edits::default()
            } else {
                let gap = &dest.data[*cursor as usize..start as usize];
                if !gap.iter().all(|&b| b == 0) && !(!reserved && s.flags == 6 && fields::nops(gap, compressed)) {
                    return Err("bad RV64 contribution padding".into());
                }
                let mut records = rows.remove(&index).unwrap_or_default();
                records.sort_by_key(|r| r.offset);
                evidence.scan(input, *s, address, &dest.data[start as usize..], &records)?
            };
            let size = s.size - edits.removed();
            if size > dest.size - start {
                return Err("contribution outside output section".into());
            }
            let end = start + size;
            *cursor = if reserved && s.flags == 6 {
                let capacity = bald_validate_placement::ordinary::reserved_size(size)
                    .map_err(|_| Unsupported("RV64 reservation overflow".into()))?;
                if capacity > dest.size - start
                    || dest.data[end as usize..(start + capacity) as usize].iter().any(|&b| b != 0)
                {
                    return Err("invalid RV64 text reservation".into());
                }
                start + capacity
            } else {
                end
            };
            evidence.report.sections += 1;
            evidence.report.bytes += size;
            evidence.report.removed_bytes += edits.removed();
            places.insert((file, index), Placement { section: *idx, address, edits });
        }
        if !rows.is_empty() {
            return Err(Unsupported(format!("input {file}: unconsumed relocation")));
        }
    }
    for (index, end) in outputs.values() {
        if *end != image.sections[*index].size {
            return Err("unexplained output extent".into());
        }
    }
    let definitions = symbols::check(&inputs, &image, &places, unit)?;
    evidence.finish(&definitions)
}
