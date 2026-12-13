//! Verify ELF64 mappings using only the output headers and requested bases.
use crate::ReadError::{Malformed as Contradiction, Unsupported};
use crate::{Elf, ReadError as Error, Section, Segment};

const PAGE: u64 = 4096;
const LOAD: u32 = 1;
const PHDR: u32 = 6;
const GNU_STACK: u32 = 0x6474_e551;

fn end(start: u64, len: u64) -> Result<u64, Error> {
    start.checked_add(len).ok_or_else(|| Contradiction(format!("address overflow at {start:#x} + {len:#x}")))
}

pub fn check(elf: &Elf<'_>, text: Option<u64>, data: Option<u64>, replaced: Option<&[u8]>) -> Result<(), Error> {
    if elf.kind != 2 {
        return Err(Contradiction("expected ET_EXEC".into()));
    }
    if elf.sections.is_empty() {
        return Err(Unsupported("expected section headers".into()));
    }
    if elf.phoff != 64 {
        return Err(Unsupported("expected program headers directly after the ELF header".into()));
    }
    let table_size = 56 * elf.segments.len() as u64;
    let headers = elf.phoff + table_size;
    let mut mapped_header = None;
    let mut phdr = None;
    let mut unwind = false;
    let mut spares = Vec::new();
    let mut sections: Vec<_> = elf
        .sections
        .iter()
        .filter(|s| s.flags & 2 != 0 && (s.size != 0 || replaced.is_some() && s.name.starts_with(b".bald.")))
        .collect();
    sections.sort_unstable_by_key(|s| s.addr);
    let mut pending = sections.as_slice();
    let mut next_page = 0;
    let mut ranges = Vec::new();
    for p in &elf.segments {
        match p.kind {
            0 => continue,
            GNU_STACK if p.filesz == 0 && p.memsz == 0 => continue,
            0x6474_e550 if replaced.is_some() => {
                let matches = elf
                    .sections
                    .iter()
                    .any(|s| s.name == b".eh_frame_hdr" && (s.addr, s.offset, s.size) == (p.vaddr, p.offset, p.filesz));
                if unwind || !matches || p.flags != 4 || p.memsz != p.filesz {
                    return Err(Contradiction("invalid PT_GNU_EH_FRAME".into()));
                }
                unwind = true;
                continue;
            }
            PHDR => {
                if phdr.is_some()
                    || !ranges.is_empty()
                    || p.offset != elf.phoff
                    || p.filesz != table_size
                    || p.memsz != table_size
                    || p.flags != 4
                {
                    return Err(Contradiction("invalid PT_PHDR".into()));
                }
                phdr = Some(p.vaddr);
                continue;
            }
            2 | 3 => return Err(Contradiction("unexpected dynamic segment or interpreter".into())),
            LOAD => {}
            kind => return Err(Unsupported(format!("program header type {kind:#x}"))),
        }
        let limit = end(p.vaddr, p.memsz)?;
        // The reader checks file extents and p_align. The OS additionally maps whole pages.
        if p.offset % PAGE != p.vaddr % PAGE {
            return Err(Contradiction(format!("invalid PT_LOAD geometry at {:#x}", p.vaddr)));
        }
        if p.memsz == 0 {
            continue;
        }
        if p.vaddr / PAGE < next_page {
            return Err(Contradiction("unordered or overlapping PT_LOAD pages".into()));
        }
        next_page = limit.div_ceil(PAGE);
        if p.filesz != 0 {
            ranges.push((p.offset, end(p.offset, p.filesz)?));
        }
        let prefix = if p.offset == 0 && p.filesz != 0 {
            if p.filesz < headers || mapped_header.replace(end(p.vaddr, elf.phoff)?).is_some() {
                return Err(Contradiction("truncated or repeated header mapping".into()));
            }
            headers
        } else {
            0
        };
        let count = pending.partition_point(|s| s.addr < limit);
        let group = &pending[..count];
        if let Some(image) = replaced
            && let [s] = group
            && s.name.starts_with(b".bald.")
        {
            spare(p, s, image)?;
            spares.push(s.name);
        } else {
            let frames =
                replaced.is_some() && matches!(group, [h, f] if h.name == b".eh_frame_hdr" && f.name == b".eh_frame");
            if replaced.is_some() && !frames && group.iter().any(|s| s.name == b".eh_frame_hdr") {
                return Err(Unsupported("expected a separate read-only unwind load".into()));
            }
            check_contents(p, group, prefix, frames)?;
        }
        pending = &pending[count..];
    }
    if unwind != replaced.is_some() {
        return Err(Contradiction("missing unwind program header".into()));
    }
    if !spares.is_empty() && spares != [b".bald.text".as_slice(), b".bald.rodata", b".bald.data"] {
        return Err(Contradiction("incomplete or repeated re-placement loads".into()));
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err(Contradiction("overlapping file ranges in PT_LOADs".into()));
    }
    if !pending.is_empty() || mapped_header.is_none() || phdr.is_some() && phdr != mapped_header {
        return Err(Contradiction("unmapped section or incorrect header mapping".into()));
    }
    let base = |name: &[u8]| elf.sections.iter().find(|s| s.flags & 2 != 0 && s.name == name).map(|s| s.addr);
    if text.is_some_and(|addr| base(b".text") != Some(addr)) || data.is_some_and(|addr| base(b".data") != Some(addr)) {
        return Err(Contradiction("wrong requested section address".into()));
    }
    if !sections.iter().any(|s| {
        (s.name == b".text" || replaced.is_some() && s.name == b".bald.text")
            && elf.entry >= s.addr
            && elf.entry - s.addr < s.size
    }) {
        return Err(Contradiction("entry outside .text".into()));
    }
    Ok(())
}

fn check_contents(p: &Segment, sections: &[&Section<'_>], prefix: u64, frames: bool) -> Result<(), Error> {
    let header_end = end(p.vaddr, prefix)?;
    let mut cursor = header_end;
    let mut initialized = prefix;
    if sections.is_empty() && (prefix == 0 || p.flags != 4) {
        return Err(Contradiction(format!("unexplained PT_LOAD at {:#x}", p.vaddr)));
    }
    for s in sections {
        let permissions = match s.name {
            b".text" => 5,
            b".rodata" | b".eh_frame" => 4,
            b".eh_frame_hdr" if frames => 4,
            b".data" | b".bss" => 6,
            _ => return Err(Unsupported(format!("allocated section {:?}", String::from_utf8_lossy(s.name)))),
        };
        let align = s.align.max(1);
        // GNU ld may share the header load with data at the next page.
        let after_headers = prefix != 0 && cursor == header_end && s.addr.is_multiple_of(PAGE);
        let alignment = if after_headers { align.max(PAGE) } else { align };
        // A shrinking search table can leave unused entries before .eh_frame.
        let placement = if frames && s.name == b".eh_frame" {
            s.addr >= cursor && s.addr.is_multiple_of(align)
        } else {
            cursor.checked_next_multiple_of(alignment) == Some(s.addr)
        };
        if !placement || p.flags != permissions {
            return Err(Contradiction(format!(
                "invalid placement or permissions for {}",
                String::from_utf8_lossy(s.name)
            )));
        }
        cursor = end(s.addr, s.size)?;
        let at = s.addr - p.vaddr;
        if s.kind == 8 {
            if at < p.filesz {
                return Err(Contradiction("BSS is file backed".into()));
            }
        } else {
            initialized = cursor - p.vaddr;
            if s.offset != end(p.offset, at)? || initialized > p.filesz {
                return Err(Contradiction(format!("wrong file mapping at {:#x}", s.addr)));
            }
        }
    }
    if frames && p.filesz == p.memsz && initialized <= p.filesz {
        return Ok(()); // Reserved read-only capacity after the frame terminator.
    }
    if cursor - p.vaddr != p.memsz || initialized != p.filesz {
        return Err(Contradiction(format!("wrong PT_LOAD extent at {:#x}", p.vaddr)));
    }
    Ok(())
}

// Code-only incremental profile. Only .bald.text may hold new content.
// Each patch load has one section and unused executable capacity is zero.
fn spare(p: &Segment, s: &Section<'_>, image: &[u8]) -> Result<(), Error> {
    let (permissions, flags, prefix, capacity) = match s.name {
        b".bald.text" => (5, 6, 0, 0x20_0000),
        b".bald.rodata" => (4, 2, 0x1_0000, 0x11_0000),
        b".bald.data" => (6, 3, 0, 0x4_0000),
        _ => return Err(Unsupported("unknown re-placement section".into())),
    };
    if p.flags != permissions
        || p.filesz != p.memsz
        || p.filesz != capacity
        || s.kind != 1
        || s.flags != flags
        || s.size > capacity - prefix
        || s.addr != end(p.vaddr, prefix)?
        || s.offset != end(p.offset, prefix)?
    {
        return Err(Contradiction("invalid re-placement segment".into()));
    }
    let tail = end(s.offset, s.size)? as usize;
    let limit = end(p.offset, p.filesz)? as usize;
    if permissions == 5 && image.get(tail..limit).is_none_or(|bytes| bytes.iter().any(|&b| b != 0)) {
        return Err(Contradiction("unexplained bytes in reserved code".into()));
    }
    Ok(())
}
