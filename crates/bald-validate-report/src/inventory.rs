use bald_validate_elf::{ReadError, parse, parse_dynamic_exec, parse_pie};
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// Report the input population independently of checked field counts. Collection,
/// folding, relaxation and generated tables can all change those counts.
pub fn objects(objects: &[&[u8]], malformed: &mut Option<usize>) -> Option<Value> {
    let mut allocated = BTreeMap::<u32, usize>::new();
    let mut other = BTreeMap::<u32, usize>::new();
    for (i, b) in objects.iter().enumerate() {
        let obj = match parse(b) {
            Ok(obj) => obj,
            Err(ReadError::Malformed(_)) => {
                *malformed = Some(i);
                return None;
            }
            Err(ReadError::Unsupported(_)) => return None,
        };
        for r in obj.relas {
            let counts = if obj.sections.get(r.section)?.flags & 2 != 0 { &mut allocated } else { &mut other };
            *counts.entry(r.kind).or_default() += 1;
        }
    }
    Some(json!({"objects":objects.len(),"allocated_relocations":allocated,"non_allocated_relocations":other}))
}

/// Partition each load into ELF headers, sections and remaining space. File
/// offsets can legitimately be mapped more than once. Count virtual bytes.
/// .tbss is part of the TLS template, not ordinary in-place zero fill.
pub fn loads(bytes: &[u8]) -> Option<Vec<Value>> {
    let elf = match bytes.get(16..18)? {
        [3, 0] => parse_pie(bytes),
        [2, 0] => parse(bytes).or_else(|_| parse_dynamic_exec(bytes)),
        _ => return None,
    }
    .ok()?;
    let mut loads = Vec::new();
    let phend = elf.phoff.checked_add(56 * elf.segments.len() as u64)?;
    let mut ranges: Vec<_> = elf
        .sections
        .iter()
        .filter(|s| s.flags & 2 != 0 && s.size != 0 && !(s.kind == 8 && s.flags & 0x400 != 0))
        .map(|s| (s.addr, s.size, s.kind == 8))
        .collect();
    ranges.sort_unstable();
    let mut sections = ranges.into_iter().peekable();
    let mut segments: Vec<_> = elf.segments.iter().filter(|s| s.kind == 1).collect();
    segments.sort_by_key(|s| s.vaddr);
    let mut prior = 0;
    for s in segments {
        let split = s.vaddr.checked_add(s.filesz)?;
        let end = s.vaddr.checked_add(s.memsz)?;
        if s.vaddr < prior || split > end || s.offset.checked_add(s.filesz)? > bytes.len() as u64 {
            return None;
        }
        prior = end;
        let mut headers = 0;
        for (a, b) in [(0, 64), (elf.phoff, phend)] {
            headers += b.min(s.offset + s.filesz).saturating_sub(a.max(s.offset));
        }
        let (mut file, mut zero) = (0, 0);
        let mut cursor = s.vaddr;
        while let Some((address, size, bss)) = sections.next_if(|v| v.0 < end) {
            if address < cursor {
                return None;
            }
            cursor = address.checked_add(size)?;
            if cursor > end || if bss { address < split } else { cursor > split } {
                return None;
            }
            if bss {
                zero += size;
            } else {
                file += size;
            }
        }
        loads.push(json!({"vaddr":s.vaddr,"flags":s.flags,"memory_bytes":s.memsz,
            "header_bytes":headers,"section_bytes":file,"zero_fill_bytes":zero,
            "file_gap_bytes":s.filesz.checked_sub(file)?.checked_sub(headers)?,
            "zero_gap_bytes":(s.memsz-s.filesz).checked_sub(zero)?}));
    }
    sections.next().is_none().then_some(loads)
}
