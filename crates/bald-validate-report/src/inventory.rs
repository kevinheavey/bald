use bald_validate_elf::{Elf, ReadError, Section, Segment, parse, parse_dynamic_exec, parse_pie};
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
            Err(ReadError::Malformed(_)) if super::malformed::foreign(b) => return None,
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

fn image(bytes: &[u8]) -> Result<Elf<'_>, String> {
    match bytes.get(16..18) {
        Some([3, 0]) => parse_pie(bytes),
        Some([2, 0]) => parse(bytes).or_else(|_| parse_dynamic_exec(bytes)),
        _ => return Err("expected ELF executable or shared library".into()),
    }
    .map_err(|e| e.to_string())
}

// .tbss is template storage and can overlap a real section at the same VA.
fn mapped(s: &Section<'_>) -> bool {
    s.flags & 2 != 0 && !(s.kind == 8 && s.flags & 0x400 != 0)
}

fn name(s: &Section<'_>) -> String {
    String::from_utf8_lossy(s.name.get(..256).unwrap_or(s.name)).into_owned()
}

// Retire only storage at the same virtual and file address no longer
// covered by a section. This deliberately says nothing about retired
// contributions within a section or whether their values were preserved.
#[derive(Default)]
pub(super) struct Previous(BTreeMap<u64, (u64, u64, String)>);

pub(super) fn previous(bytes: &[u8]) -> Previous {
    let Ok(elf) = image(bytes) else { return Previous::default() };
    let mut slots = Previous::default();
    for s in elf.sections.iter().filter(|s| mapped(s) && s.kind != 8 && s.size > 0) {
        let Some(end) = s.addr.checked_add(s.size) else { return Previous::default() };
        slots.0.insert(end, (s.addr, s.offset, name(s)));
    }
    slots
}

fn role(s: &Section<'_>) -> &'static str {
    match s.name {
        b".dynsym"
        | b".dynstr"
        | b".gnu.hash"
        | b".hash"
        | b".gnu.version"
        | b".gnu.version_r"
        | b".gnu.version_d"
        | b".interp"
        | b".dynamic"
        | b".got"
        | b".got.plt"
        | b".plt"
        | b".plt.sec"
        | b".plt.got"
        | b".iplt"
        | b".igot"
        | b".rela.dyn"
        | b".relr.dyn"
        | b".rela.plt"
        | b".rela.iplt"
        | b".eh_frame_hdr"
        | b".note.gnu.build-id" => "generated",
        b".bald.text" | b".bald.data" | b".bald.rodata" => "replacement",
        _ if s.kind == 8 => "zero_fill",
        _ => "section",
    }
}

struct Load<'a> {
    segment: &'a Segment,
    split: u64,
    previous: &'a Previous,
    spare: bool,
    relro_end: Option<u64>,
    regions: Vec<Value>,
    totals: BTreeMap<&'static str, u64>,
}

impl Load<'_> {
    fn region(&mut self, start: u64, end: u64, kind: &'static str, label: Option<&str>) {
        if start == end {
            return;
        }
        let offset = (start < self.split).then(|| self.segment.offset + (start - self.segment.vaddr));
        self.regions.push(json!({"vaddr":start,"file_offset":offset,"bytes":end-start,"kind":kind,"section":label}));
        *self.totals.entry(kind).or_default() += end - start;
    }

    // Check the emitted partition independently of the walk that built it.
    fn complete(&self) -> Result<(), String> {
        let mut cursor = self.segment.vaddr;
        for region in &self.regions {
            if region["vaddr"] != cursor {
                return Err(format!("missing or repeated load bytes at {cursor:#x}"));
            }
            cursor = end(cursor, region["bytes"].as_u64().ok_or("missing region size")?)?;
        }
        let p = self.segment;
        if cursor != end(p.vaddr, p.memsz)? || self.totals.values().sum::<u64>() != p.memsz {
            return Err(format!("incomplete load inventory at {:#x}", p.vaddr));
        }
        Ok(())
    }

    fn gap(&mut self, mut start: u64, end: u64, before: &[u8], next: Option<&Section<'_>>) {
        if start == end {
            return;
        }
        let kind = if self.spare {
            "replacement_spare"
        } else if self.relro_end == Some(end)
            || next.is_some_and(|s| {
                s.name == b".got.plt" && self.relro_end.is_some_and(|r| end.checked_add(24) == Some(r))
            })
        {
            "relro_padding"
        } else if next.is_some_and(|s| start.checked_next_multiple_of(s.align.max(1)) == Some(end))
            || before == b"headers" && start.checked_next_multiple_of(4096) == Some(end)
            || before == b".data"
                && next.is_some_and(|s| s.name == b".bss")
                && start.checked_next_multiple_of(8) == Some(end)
        {
            "alignment"
        } else {
            match before {
                b".eh_frame_hdr" | b".eh_frame" => "unwind_gap",
                b".rela.dyn" | b".relr.dyn" => "relocation_gap",
                _ => "unclassified_gap",
            }
        };
        let file_end = end.min(self.split);
        if start < file_end {
            for (&limit, (addr, offset, old)) in self.previous.0.range((start + 1)..) {
                if *addr >= file_end {
                    break;
                }
                let a = start.max(*addr);
                let b = file_end.min(limit);
                if a >= b || offset.checked_add(a - addr) != Some(self.segment.offset + (a - self.segment.vaddr)) {
                    continue;
                }
                self.region(start, a, kind, None);
                self.region(a, b, "retired", Some(old));
                start = b;
            }
            // An old section can explain a prefix, leaving only the
            // alignment bytes required by the next ordinary section.
            let file_kind = if kind == "unclassified_gap"
                && next.is_some_and(|s| start.checked_next_multiple_of(s.align.max(1)) == Some(end))
            {
                "alignment"
            } else {
                kind
            };
            self.region(start, file_end, file_kind, None);
            start = file_end;
        }
        self.region(start, end, kind, None);
    }
}

fn end(addr: u64, size: u64) -> Result<u64, String> {
    addr.checked_add(size).ok_or_else(|| format!("range overflow at {addr:#x}"))
}

/// A disjoint virtual partition. The nominal file range can appear at
/// several addresses. Never count the same virtual byte twice.
pub(super) fn loads(bytes: &[u8], previous: &Previous) -> Result<Vec<Value>, String> {
    if bytes.get(16..18) == Some(&[1, 0]) {
        parse(bytes).map_err(|e| e.to_string())?;
        return Ok(Vec::new());
    }
    let elf = image(bytes)?;
    let mut loads = Vec::new();
    let headers = end(elf.phoff, 56 * elf.segments.len() as u64)?;
    if elf.phoff != 64 {
        return Err("non-contiguous program headers".into());
    }
    let mut ranges: Vec<_> = elf
        .sections
        .iter()
        .filter(|s| mapped(s) && (s.size != 0 || s.name.starts_with(b".bald.") || s.name == b".relr.dyn"))
        .collect();
    ranges.sort_unstable_by_key(|s| (s.addr, s.size));
    let mut sections = ranges.as_slice();
    let mut segments: Vec<_> = elf.segments.iter().filter(|s| s.kind == 1 && s.memsz > 0).collect();
    segments.sort_by_key(|s| s.vaddr);
    let relro = elf.segments.iter().find(|s| s.kind == 0x6474e552);
    let mut prior = 0;
    for p in segments {
        let split = end(p.vaddr, p.filesz)?;
        let limit = end(p.vaddr, p.memsz)?;
        if p.vaddr < prior {
            return Err(format!("overlapping loads at {:#x}", p.vaddr));
        }
        if split > limit || end(p.offset, p.filesz)? > bytes.len() as u64 {
            return Err(format!("invalid load extent at {:#x}", p.vaddr));
        }
        prior = limit;
        let (group, remaining) = sections.split_at(sections.partition_point(|s| s.addr < limit));
        sections = remaining;
        let mut load = Load {
            segment: p,
            split,
            previous,
            spare: group.first().is_some_and(|s| s.name.starts_with(b".bald.")),
            relro_end: relro.filter(|r| r.vaddr == p.vaddr).and_then(|r| r.vaddr.checked_add(r.memsz)),
            regions: Vec::new(),
            totals: BTreeMap::new(),
        };
        let prefix = if p.offset == 0 && p.filesz != 0 { headers } else { 0 };
        if prefix > p.filesz {
            return Err("truncated ELF header mapping".into());
        }
        let mut cursor = p.vaddr + prefix;
        if prefix > 0 {
            let unused = 56 * elf.segments.iter().rev().take_while(|s| s.kind == 0).count() as u64;
            load.region(p.vaddr, cursor - unused, "headers", None);
            load.region(cursor - unused, cursor, "unused_headers", None);
        }
        let mut before: &[u8] = if prefix == 0 { b"" } else { b"headers" };
        let (mut file, mut zero) = (0, 0);
        for s in group {
            if s.addr < cursor {
                return Err(format!("overlap at {:#x} in {}", s.addr, name(s)));
            }
            let stop = end(s.addr, s.size)?;
            if stop > limit
                || if s.kind == 8 { s.addr < split } else { stop > split || s.offset != p.offset + (s.addr - p.vaddr) }
            {
                return Err(format!("wrong mapping for {} at {:#x}", name(s), s.addr));
            }
            load.gap(cursor, s.addr, before, Some(s));
            load.region(s.addr, stop, role(s), Some(&name(s)));
            cursor = stop;
            before = s.name;
            if s.kind == 8 { zero += s.size } else { file += s.size }
        }
        load.gap(cursor, limit, before, None);
        load.complete()?;
        loads.push(json!({"vaddr":p.vaddr,"flags":p.flags,"memory_bytes":p.memsz,
            "header_bytes":prefix,"section_bytes":file,"zero_fill_bytes":zero,
            "file_gap_bytes":p.filesz-file-prefix,"zero_gap_bytes":(p.memsz-p.filesz)-zero,
            "by_kind":load.totals,"regions":load.regions}));
    }
    if let Some(s) = sections.first() {
        return Err(format!("unmapped section {}", name(s)));
    }
    Ok(loads)
}

#[cfg(test)]
mod tests {
    use super::{Load, Previous, Segment};
    use std::collections::BTreeMap;

    #[test]
    fn only_retire_old_slots_at_the_same_file_and_memory_locations() {
        let segment = Segment { kind: 1, flags: 4, offset: 64, vaddr: 128, filesz: 40, memsz: 48, align: 8 };
        let old = Previous(BTreeMap::from([
            (140, (128, 64, ".dynsym".into())),
            (148, (144, 12, ".dynstr".into())), // remapped at another offset
            (176, (160, 96, ".gnu.hash".into())),
        ]));
        let mut load = Load {
            segment: &segment,
            split: 168,
            previous: &old,
            spare: true,
            relro_end: None,
            regions: Vec::new(),
            totals: BTreeMap::new(),
        };
        load.region(128, 136, "generated", Some(".dynsym"));
        load.gap(136, 176, b".dynsym", None);
        assert_eq!(load.totals, BTreeMap::from([("generated", 8), ("retired", 12), ("replacement_spare", 28)]));
        assert_eq!(load.regions[1]["section"], ".dynsym");
        assert_eq!(load.regions[3]["section"], ".gnu.hash");
        assert_eq!(load.regions[3]["file_offset"], 96);
        assert!(load.regions[4]["file_offset"].is_null());
        load.complete().unwrap();
        // The by-kind totals still balance despite the missing range.
        load.regions.remove(2);
        assert!(load.complete().is_err());
    }
}
