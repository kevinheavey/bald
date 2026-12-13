//! Verify ELF64 mappings using only the output headers and requested bases.
use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Section, Segment};

const PAGE: u64 = 4096;
const LOAD: u32 = 1;
const PHDR: u32 = 6;
const GNU_STACK: u32 = 0x6474_e551;
const GNU_RELRO: u32 = 0x6474_e552;
const GNU_PROPERTY: u32 = 0x6474_e553;
const NOTE: u32 = 4;

fn end(start: u64, len: u64) -> Result<u64, Error> {
    start.checked_add(len).ok_or_else(|| Contradiction(format!("address overflow at {start:#x} + {len:#x}")))
}

pub fn check(elf: &Elf<'_>, text: Option<u64>, data: Option<u64>, replaced: Option<&[u8]>) -> Result<(), Error> {
    check_static(elf, text, data, replaced, replaced.is_some(), false)
}

pub fn check_static(
    elf: &Elf<'_>,
    text: Option<u64>,
    data: Option<u64>,
    replaced: Option<&[u8]>,
    frame_header: bool,
    clone_table: bool,
) -> Result<(), Error> {
    if elf.kind != 2 {
        return Err(Contradiction("expected ET_EXEC".into()));
    }
    check_loads(elf, text, data, replaced, false, frame_header, clone_table)
}

/// Check the mapping part of the PIE profile. The dynamic checker must
/// separately verify PT_INTERP and PT_DYNAMIC and their associated sections.
pub fn check_pie(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.kind != 3 {
        return Err(Contradiction("expected ET_DYN".into()));
    }
    check_loads(elf, None, None, None, false, false, false)
}

/// A shared library has no executable entry in this profile.
pub fn check_shared(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.kind != 3 || elf.entry != 0 {
        return Err(Contradiction("expected shared ET_DYN with no entry".into()));
    }
    check_loads(elf, None, None, None, true, false, false)
}

fn check_loads(
    elf: &Elf<'_>,
    text: Option<u64>,
    data: Option<u64>,
    replaced: Option<&[u8]>,
    shared: bool,
    frame_header: bool,
    clone_table: bool,
) -> Result<(), Error> {
    let pie = elf.kind == 3;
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
        // The separately checked TLS module zero-fills .tbss. It can
        // overlap ordinary data and does not occupy space in a PT_LOAD.
        .filter(|s| !((!pie || shared) && s.name == b".tbss" && s.kind == 8 && s.flags == 0x403))
        .filter(|s| s.flags & 2 != 0 && (s.size != 0 || replaced.is_some() && s.name.starts_with(b".bald.")))
        .collect();
    sections.sort_unstable_by_key(|s| s.addr);
    let properties = sections.iter().any(|s| s.name == b".note.gnu.property");
    let other_notes = sections.iter().any(|s| matches!(s.name, b".note.gnu.build-id" | b".note.ABI-tag"));
    let mut protections = elf.segments.iter().filter(|p| p.kind == GNU_RELRO);
    let mut relro = protections.next();
    if protections.next().is_some() {
        return Err(Contradiction("duplicate PT_GNU_RELRO".into()));
    }
    let mut pending = sections.as_slice();
    let mut next_page = 0;
    let mut ranges = Vec::new();
    for p in &elf.segments {
        match p.kind {
            0 => continue,
            GNU_STACK if p.filesz == 0 && p.memsz == 0 => continue,
            0x6474_e550 if frame_header => {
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
            GNU_RELRO => continue,
            7 if !pie || shared => continue, // PT_TLS is checked against the input module.
            // Separate note checkers match payloads and their headers.
            NOTE if properties || other_notes => continue,
            GNU_PROPERTY if properties => continue,
            2 | 3 if pie => continue,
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
            let unwind_sections = match group {
                [ro, rest @ ..] if ro.name == b".rodata" => rest,
                _ => group,
            };
            // GNU and LLD put .gcc_except_table on opposite sides of this pair.
            let unwind_sections = match unwind_sections {
                [lsda, rest @ ..] | [rest @ .., lsda] if lsda.name == b".gcc_except_table" => rest,
                _ => unwind_sections,
            };
            let frames = frame_header
                && matches!(unwind_sections, [h, f] if h.name == b".eh_frame_hdr" && f.name == b".eh_frame");
            if frame_header && !frames && group.iter().any(|s| s.name == b".eh_frame_hdr") {
                return Err(Unsupported("expected adjacent read-only unwind sections".into()));
            }
            check_contents(p, group, prefix, frames, elf, &mut relro, clone_table)?;
        }
        pending = &pending[count..];
    }
    if relro.is_some() {
        return Err(Contradiction("unexpected PT_GNU_RELRO".into()));
    }
    if unwind != frame_header {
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
    if !shared
        && !sections.iter().any(|s| {
            (s.name == b".text" || replaced.is_some() && s.name == b".bald.text")
                && elf.entry >= s.addr
                && elf.entry - s.addr < s.size
        })
    {
        return Err(Contradiction("entry outside .text".into()));
    }
    Ok(())
}

// Only the initial protected sections of a writable load may be rounded
// up to the end of their page. No ordinary writable data can share it.
fn protected_prefix(
    load: &Segment,
    sections: &[&Section<'_>],
    relro: &mut Option<&Segment>,
    pie: bool,
) -> Result<(usize, u64), Error> {
    // A fully protected PLT GOT is allowed only when the client checker
    // verifies eager binding or no lazily written slots are present.
    let relro_end = relro.and_then(|p| p.vaddr.checked_add(p.memsz));
    let protected = |s: &&Section<'_>| {
        matches!(
            s.name,
            b".preinit_array" | b".init_array" | b".fini_array" | b".data.rel.ro" | b".dynamic" | b".got" | b".tdata"
        ) || (pie || s.size == 24)
            && s.name == b".got.plt"
            && relro_end.is_some_and(|end| s.addr.checked_add(s.size).is_some_and(|limit| limit <= end))
    };
    let count = sections.iter().take_while(|s| protected(s)).count();
    if sections[count..].iter().any(protected) {
        return Err(Contradiction("RELRO sections must precede writable data".into()));
    }
    if count == 0 {
        return Ok((0, 0));
    }
    let segment = relro.take().ok_or_else(|| Contradiction("missing PT_GNU_RELRO".into()))?;
    let last = sections[count - 1];
    let limit = end(last.addr, last.size)?
        .checked_next_multiple_of(PAGE)
        .ok_or_else(|| Contradiction("RELRO page overflow".into()))?;
    if segment.flags != 4
        || load.flags != 6
        || segment.offset != load.offset
        || segment.vaddr != load.vaddr
        || segment.filesz != load.filesz.min(segment.memsz)
        || end(segment.vaddr, segment.memsz)? != limit
    {
        return Err(Contradiction("invalid PT_GNU_RELRO".into()));
    }
    Ok((count, segment.memsz))
}

fn check_contents(
    p: &Segment,
    sections: &[&Section<'_>],
    prefix: u64,
    frames: bool,
    elf: &Elf<'_>,
    relro: &mut Option<&Segment>,
    clone_table: bool,
) -> Result<(), Error> {
    let pie = elf.kind == 3;
    let header_end = end(p.vaddr, prefix)?;
    let mut cursor = header_end;
    let mut initialized = prefix;
    if sections.is_empty() && (prefix == 0 || p.flags != 4) {
        return Err(Contradiction(format!("unexplained PT_LOAD at {:#x}", p.vaddr)));
    }
    let (protected, relro_size) = protected_prefix(p, sections, relro, pie)?;
    for (index, s) in sections.iter().enumerate() {
        let permissions = match s.name {
            b".text" => 5,
            b".init" | b".fini" | b".iplt" if !pie => 5,
            b".rela.iplt" if !pie => 4,
            b".igot" if !pie => 6,
            b".gcc_except_table" | b".note.ABI-tag" | b"rodata.cst32" if !pie => 4,
            b".rodata" | b".eh_frame" | b".note.gnu.property" | b".note.gnu.build-id" => 4,
            b".gnu.version" | b".gnu.version_d" | b".hash" | b".gnu.hash" | b".dynsym" | b".dynstr" | b".rela.dyn"
            | b".relr.dyn" | b".interp"
                if pie =>
            {
                4
            }
            b".gnu.version_r" | b".rela.plt" if pie => 4,
            b".plt" | b".plt.got" if pie && s.kind == 1 && s.flags == 6 => 5,
            b".dynamic" if pie => 6,
            b".tdata" if (!pie || elf.entry == 0) && s.kind == 1 && s.flags == 0x403 => 6,
            b".preinit_array" | b".init_array" | b".fini_array" if !pie => 6,
            b".got" | b".got.plt" if s.kind == 1 && s.flags == 3 => 6,
            b".data.rel.ro" if s.kind == 1 && s.flags == 3 => 6,
            b".eh_frame_hdr" if frames => 4,
            b".data" | b".bss" => 6,
            _ => return Err(Unsupported(format!("allocated section {:?}", String::from_utf8_lossy(s.name)))),
        };
        let align = s.align.max(1);
        // GNU ld may share the header load with data at the next page.
        let after_headers = prefix != 0 && cursor == header_end && s.addr.is_multiple_of(PAGE);
        let after_relro = index != 0 && index == protected;
        // GNU ld places the three reserved lazy PLT words immediately
        // before the RELRO boundary. Every JUMP_SLOT remains writable.
        let lazy_prefix =
            pie && after_relro && s.name == b".got.plt" && s.size > 24 && end(s.addr, 24)? == end(p.vaddr, relro_size)?;
        let alignment = if after_headers || after_relro { align.max(PAGE) } else { align };
        // .tbss can align the ordinary section following .tdata without
        // consuming load space. The TLS checker verifies its exact start.
        let after_tls = index > 0
            && sections[index - 1].name == b".tdata"
            && elf.sections.iter().any(|bss| {
                bss.name == b".tbss"
                    && bss.addr >= cursor
                    && bss.addr.checked_next_multiple_of(alignment) == Some(s.addr)
            });
        // A shrinking search table can leave unused entries before .eh_frame.
        let placement = if lazy_prefix || frames && s.name == b".eh_frame" {
            s.addr >= cursor && s.addr.is_multiple_of(align)
        } else {
            after_tls || cursor.checked_next_multiple_of(alignment) == Some(s.addr)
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
    // A RELRO prefix may include the page tail explicitly in memory
    // and/or on disk, even if only BSS (or nothing) follows.
    let page_tail = protected == sections.len() && p.memsz == relro_size;
    let file_tail = protected != 0 && p.filesz == relro_size;
    // A discarded empty GCC clone table can still align the end of
    // file-backed data. BSS itself must remain entirely zero-filled.
    let marker = clone_table
        && matches!(sections, [.., data, bss]
        if data.name == b".data" && bss.name == b".bss"
        && bss.offset == end(p.offset, p.filesz)?
        && end(p.vaddr, initialized)?.checked_next_multiple_of(8) == Some(end(p.vaddr, p.filesz)?));
    if (!page_tail && cursor - p.vaddr != p.memsz) || (!file_tail && !marker && initialized != p.filesz) {
        return Err(Contradiction(format!("wrong PT_LOAD extent at {:#x}", p.vaddr)));
    }
    Ok(())
}

// Incremental placement permits spare code, read-only and writable loads.
// Each patch load has one section and its unused capacity is zero.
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
    let tail = end(s.offset, s.size)?;
    let limit = end(p.offset, p.filesz)?;
    for range in [p.offset..s.offset, tail..limit] {
        if image.get(range.start as usize..range.end as usize).is_none_or(|bytes| bytes.iter().any(|&b| b != 0)) {
            return Err(Contradiction(format!("unexplained bytes outside {}", String::from_utf8_lossy(s.name))));
        }
    }
    Ok(())
}
