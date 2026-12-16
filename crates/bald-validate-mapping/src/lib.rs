//! Verify ELF mappings using only the output headers and requested bases.
#![forbid(unsafe_code)]

use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Section, Segment};

use bald_validate_history::{relr, tls, unwind};
use bald_validate_reserve::{self as hosted, tables::Initial};

/// Restrict default-script data limits to a last, nonempty .data or
/// .bss. In particular, never guess a fallback for an absent section.
pub fn data_limit(image: &Elf<'_>, name: &[u8]) -> Result<(usize, u64), Error> {
    let initialized = match name {
        b"_edata" => true,
        b"_end" | b"__bss_start" => false,
        _ => return Err(Unsupported("unknown data limit".into())),
    };
    let (section, s) = image
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| s.size != 0 && s.flags & 2 != 0 && (!initialized || s.kind != 8))
        .max_by_key(|(_, s)| s.addr)
        .filter(|(_, s)| {
            image.kind == 2
                && !bald_validate_elf::dynamic::is_client(image)
                && s.flags == 3
                && if initialized { s.name == b".data" && s.kind == 1 } else { s.name == b".bss" && s.kind == 8 }
        })
        .ok_or_else(|| Unsupported("expected static data limit".into()))?;
    let value =
        if name == b"__bss_start" { s.addr } else { s.addr.checked_add(s.size).ok_or("data limit overflow")? };
    Ok((section, value))
}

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

/// An incremental ELF64 image ends the header table with four unused
/// entries. Keep these in the ELF for checking the complete mapped extent,
/// but exclude them when checking target-specific header kinds.
pub fn without_reserved<'a>(image: &'a Elf<'_>, output: &[u8]) -> Result<&'a [Segment], Error> {
    let count = image.segments.len().checked_sub(4).ok_or("short incremental header table")?;
    let start = image.phoff as usize + count * 56;
    if output.get(start..start + 4 * 56) != Some(&[0; 4 * 56]) {
        return Err("wrong reserved program headers".into());
    }
    Ok(&image.segments[..count])
}

pub fn check(elf: &Elf<'_>, text: Option<u64>, data: Option<u64>, replaced: Option<&[u8]>) -> Result<(), Error> {
    check_static(elf, text, data, replaced, replaced.is_some(), false, None)
}

/// Static ELF32 uses a shorter main header and shorter program headers.
/// The caller checks architecture-specific flags and 32-bit extents.
pub fn check32(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.kind != 2 {
        return Err(Contradiction("expected ET_EXEC".into()));
    }
    check_loads(elf, None, None, None, Profile { elf32: true, ..Profile::default() }, Padding::Plain)
}

/// The admitted SECTIONS grammar locates every load explicitly and omits
/// FILEHDR and PHDRS. The header bytes remain outside all load segments.
pub fn check_script(elf: &Elf<'_>, implicit_text_entry: bool) -> Result<(), Error> {
    if elf.kind != 2
        || elf
            .segments
            .iter()
            .any(|p| p.kind == LOAD && p.filesz != 0 && p.offset < elf.phoff + 56 * elf.segments.len() as u64)
    {
        return Err(Contradiction("unexpected mapped headers in scripted executable".into()));
    }
    check_loads(
        elf,
        None,
        None,
        None,
        Profile { scripted: true, implicit_text_entry, ..Profile::default() },
        Padding::Plain,
    )
}

pub fn check_static(
    elf: &Elf<'_>,
    text: Option<u64>,
    data: Option<u64>,
    replaced: Option<&[u8]>,
    frame_header: bool,
    clone_table: bool,
    previous: Option<(&Elf<'_>, &[u8])>,
) -> Result<(), Error> {
    if elf.kind != 2 {
        return Err(Contradiction("expected ET_EXEC".into()));
    }
    check_loads(
        elf,
        text,
        data,
        replaced,
        Profile { frames: frame_header, ..Profile::default() },
        if clone_table { Padding::CloneTable(None) } else { Padding::Plain },
    )?;
    // An assembly-only link can request a search table with no FDEs.
    // Only a current or prior table can leave inactive rows to check.
    if let Some(image) = replaced
        && (frame_header || previous.is_some_and(|(old, _)| old.sections.iter().any(|s| s.name == b".eh_frame_hdr")))
    {
        unwind::frame_spare(elf, image, previous)?;
    }
    Ok(())
}

/// Static AArch64 links align the protected GOT to 64 KiB. LLD can
/// instead describe a 4 KiB RELRO tail explicitly as NOBITS. Require
/// this tail to occupy exactly the zero-fill part of a dedicated load.
pub fn check_aarch64(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.kind != 2 {
        return Err(Contradiction("expected ET_EXEC".into()));
    }
    let mut pads = elf.sections.iter().filter(|s| s.name == b".relro_padding");
    let page = if let Some(pad) = pads.next() {
        let got = elf
            .sections
            .iter()
            .find(|s| s.name == b".got" && s.flags == 3 && s.kind == 1 && s.size != 0)
            .ok_or("missing GOT before RELRO padding")?;
        let limit = end(got.addr, got.size)?.checked_next_multiple_of(PAGE).ok_or("RELRO page overflow")?;
        if pads.next().is_some()
            || pad.size == 0
            || (pad.kind, pad.flags, pad.align, pad.entsize, pad.info, pad.link) != (8, 3, 1, 0, 0, 0)
            || pad.addr != end(got.addr, got.size)?
            || pad.offset != end(got.offset, got.size)?
            || end(pad.addr, pad.size)? != limit
            || !elf
                .segments
                .iter()
                .any(|p| p.kind == LOAD && p.vaddr == got.addr && p.filesz == got.size && p.memsz == limit - got.addr)
        {
            return Err("invalid AArch64 RELRO padding".into());
        }
        PAGE
    } else {
        65536
    };
    let profile = Profile { arm_relro: Some(page), ..Profile::default() };
    check_loads(elf, None, None, None, profile, Padding::Plain)
}

/// Check the mapping part of the PIE profile. The dynamic checker must
/// separately verify PT_INTERP and PT_DYNAMIC and their associated sections.
pub fn check_pie(elf: &Elf<'_>) -> Result<(), Error> {
    if elf.segments.iter().any(|s| s.kind == 7) {
        return Err(Unsupported("standalone mapping needs a TLS proof".into()));
    }
    check_dynamic(elf, false, false)
}

#[derive(Clone, Copy)]
enum Padding<'a> {
    Plain,
    CloneTable(Option<&'a [u8]>),
    Reserved(&'a [u8]),
    Hosted(&'a [u8], bool, Option<&'a Initial>, Option<&'a Initial>),
}

pub fn check_reserved_pie(
    elf: &Elf<'_>,
    image: &[u8],
    replaced: bool,
    previous: Option<(&Elf<'_>, &[u8])>,
) -> Result<(), Error> {
    if elf.kind != 3 {
        return Err(Contradiction("expected ET_DYN".into()));
    }
    let retired = if replaced { tls::prefix(elf, image, previous)? } else { None };
    let relr = if replaced { relr::slot(elf, image, previous)? } else { None };
    let profile = Profile { frames: replaced, retired, relr, ..Profile::default() };
    check_loads(elf, None, None, replaced.then_some(image), profile, Padding::Reserved(image))?;
    if replaced {
        unwind::frame_spare(elf, image, previous)?;
    }
    Ok(())
}

/// A shared library has no executable entry in this profile.
pub fn check_dynamic(elf: &Elf<'_>, shared: bool, frames: bool) -> Result<(), Error> {
    if elf.kind != 3 || shared && elf.entry != 0 {
        return Err(Contradiction("expected ET_DYN with matching entry policy".into()));
    }
    check_loads(elf, None, None, None, Profile { shared, frames, ..Profile::default() }, Padding::Plain)
}

#[derive(Clone, Copy, Default)]
struct Profile {
    scripted: bool,
    implicit_text_entry: bool,
    elf32: bool,
    shared: bool,
    client: bool,
    frames: bool,
    retired: Option<(u64, u64)>,
    tls_tail: u64,
    relr: Option<(u64, u64)>,
    arm_relro: Option<u64>,
}

/// Check a hosted executable. The client checker additionally verifies the
/// interpreter request and path, dynamic tags and eager/lazy binding.
pub fn check_client(elf: &Elf<'_>, pie: bool, frame_header: bool, clone_image: Option<&[u8]>) -> Result<(), Error> {
    let padding = clone_image.map_or(Padding::Plain, |bytes| Padding::CloneTable(Some(bytes)));
    client_loads(elf, pie, false, frame_header, padding, None)
}

/// Require hosted segment conventions, no interpreter and no entry point.
/// The client checker additionally requires a matching SONAME.
pub fn check_hosted_shared(elf: &Elf<'_>, frames: bool, clone_image: Option<&[u8]>) -> Result<(), Error> {
    let padding = clone_image.map_or(Padding::Plain, |bytes| Padding::CloneTable(Some(bytes)));
    client_loads(elf, true, true, frames, padding, None)
}

/// A GNU incremental CRT link reserves loader and unwind tables even
/// when ordinary functions are still laid out contiguously.
pub fn check_incremental_client(
    elf: &Elf<'_>,
    image: &[u8],
    clone_table: bool,
    shared: bool,
    old: Option<&Initial>,
) -> Result<Option<u64>, Error> {
    let moved = hosted::tables::moved(elf, image, old)?;
    let transfer = hosted::tls::transfer(elf, image, old.and_then(|t| t.tls.as_ref()))?;
    client_loads(elf, true, shared, true, Padding::Hosted(image, clone_table, moved, old), transfer.as_ref())?;
    if shared
        && moved.is_none()
        && transfer.is_none()
        && let Some(initial) = old
    {
        return initial.got_spare(elf);
    }
    Ok(transfer.map(|t| t.spare))
}

/// This is only a layout proposal. The complete ordered set of patch
/// loads, their capacities and their contents must be checked separately.
pub fn hosted_spares(elf: &Elf<'_>) -> bool {
    elf.sections.iter().any(|s| s.name.starts_with(b".bald.") && s.flags & 2 != 0)
}

fn client_loads(
    elf: &Elf<'_>,
    pie: bool,
    shared: bool,
    frame_header: bool,
    padding: Padding<'_>,
    transfer: Option<&hosted::tls::Transfer>,
) -> Result<(), Error> {
    if shared && (elf.entry != 0 || elf.segments.iter().any(|p| p.kind == 3)) {
        return Err(Contradiction("expected shared ET_DYN with no interpreter or entry".into()));
    }
    if !matches!((elf.kind, pie), (3, true) | (2, false)) {
        return Err(Contradiction("wrong executable type for dynamic client".into()));
    }
    for (kind, name, permissions, ty, align) in [(2, b".dynamic".as_slice(), 6, 6, 8), (3, b".interp", 4, 1, 1)] {
        let mut segments = elf.segments.iter().filter(|p| p.kind == kind);
        let mut sections = elf.sections.iter().filter(|s| s.name == name);
        match (segments.next(), sections.next()) {
            (None, None) if kind == 3 => continue,
            (Some(p), Some(s))
                if segments.next().is_none()
                    && sections.next().is_none()
                    && s.flags & 2 != 0
                    && s.kind == ty
                    && p.align == align
                    && s.size != 0
                    && (p.offset, p.vaddr, p.filesz, p.memsz, p.flags)
                        == (s.offset, s.addr, s.size, s.size, permissions) => {}
            _ => return Err(Contradiction(format!("invalid client mapping for {}", String::from_utf8_lossy(name)))),
        }
    }
    let profile = Profile {
        shared,
        client: true,
        frames: frame_header,
        retired: transfer.map(|t| t.retired),
        tls_tail: transfer.map_or(0, |t| t.tail),
        ..Profile::default()
    };
    let replacement = match padding {
        Padding::Hosted(image, ..) if hosted_spares(elf) => Some(image),
        Padding::Plain | Padding::CloneTable(_) | Padding::Reserved(_) | Padding::Hosted(..) => None,
    };
    check_loads(elf, None, None, replacement, profile, padding)
}

fn check_loads(
    elf: &Elf<'_>,
    text: Option<u64>,
    data: Option<u64>,
    replaced: Option<&[u8]>,
    profile: Profile,
    padding: Padding<'_>,
) -> Result<(), Error> {
    let Profile { shared, client, frames: frame_header, retired, .. } = profile;
    let dynamic = elf.kind == 3 || client;
    if elf.sections.is_empty() {
        return Err(Unsupported("expected section headers".into()));
    }
    let (main_size, row_size) = if profile.elf32 { (52, 32) } else { (64, 56) };
    if elf.phoff != main_size {
        return Err(Unsupported("expected program headers directly after the ELF header".into()));
    }
    let table_size = row_size * elf.segments.len() as u64;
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
        .filter(|s| !(profile.arm_relro == Some(PAGE) && s.name == b".relro_padding"))
        .filter(|s| !(s.name == b".tbss" && s.kind == 8 && s.flags == 0x403))
        .filter(|s| {
            s.flags & 2 != 0
                && (s.size != 0
                    || replaced.is_some() && s.name.starts_with(b".bald.")
                    || profile.relr.is_some() && s.name == b".relr.dyn")
        })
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
                if unwind || !matches || p.flags != 4 || p.memsz != p.filesz || client && p.align != 4 {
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
            7 => continue, // PT_TLS is checked against the input module.
            // Separate note checkers match payloads and their headers.
            NOTE if properties || other_notes => continue,
            GNU_PROPERTY if properties => continue,
            3 if client && !ranges.is_empty() => return Err(Contradiction("PT_INTERP after PT_LOAD".into())),
            2 | 3 if dynamic => continue,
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
            retired.filter(|(base, _)| *base == p.vaddr).map_or(0, |(_, bytes)| bytes)
        };
        let count = pending.partition_point(|s| s.addr < limit);
        let group = &pending[..count];
        if let Some(image) = replaced
            && let [s, extra @ ..] = group
            && (client || extra.is_empty())
            && s.name.starts_with(b".bald.")
        {
            let reserved_rela = dynamic && sections.iter().any(|s| s.name == b".rela.dyn");
            if client {
                let Padding::Hosted(_, _, moved, _) = padding else { return Err("unexpected hosted spares".into()) };
                hosted::spare(elf, p, s, image, extra, moved)?;
            } else {
                spare(p, s, image, reserved_rela)?;
            }
            spares.push(s.name);
        } else {
            let unwind_sections = match group {
                // LLD can emit all-merge rodata after the ordinary probe base.
                [base, ro, rest @ ..] if client && base.name == b".stapsdt.base" && ro.name == b".rodata" => rest,
                [ro, rest @ ..] if ro.name == b".rodata" => rest,
                _ => group,
            };
            // Input-derived registry sections can follow LLD's rodata.
            // check_contents still covers each full section and its gaps.
            let mut unwind_sections = unwind_sections;
            while let [s, rest @ ..] = unwind_sections
                && client
                && s.kind == 1
                && match s.name {
                    b"xray_instr_map" | b"xray_fn_idx" => s.flags == 0x82,
                    _ => s.flags & !0x20_0000 == 2,
                }
                && bald_validate_elf::is_identifier(s.name)
            {
                unwind_sections = rest;
            }
            // GNU can put the property note after optional .rodata in
            // the unwind load. Its contents and note headers are checked
            // separately. Keep the complete group for check_contents.
            let unwind_sections = match unwind_sections {
                [note, rest @ ..] if dynamic && note.name == b".note.gnu.property" => rest,
                _ => unwind_sections,
            };
            let unwind_sections = match unwind_sections {
                [pool, rest @ ..] if !dynamic && pool.name == b"rodata.cst32" => rest,
                _ => unwind_sections,
            };
            let unwind_sections = match unwind_sections {
                [gdb, rest @ ..] if client && gdb.name == b".debug_gdb_scripts" => rest,
                _ => unwind_sections,
            };
            // A hosted libstdc++ link can place the SystemTap probe
            // base before the LSDA and the adjacent unwind pair.
            let unwind_sections = match unwind_sections {
                [base, rest @ ..] if client && base.name == b".stapsdt.base" => rest,
                _ => unwind_sections,
            };
            // GNU may place the ABI note after the unwind pair.
            let unwind_sections = match unwind_sections {
                [rest @ .., note] if client && note.name == b".note.ABI-tag" => rest,
                _ => unwind_sections,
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
            check_contents(p, group, prefix, Profile { frames, ..profile }, elf, &mut relro, padding)?;
        }
        pending = &pending[count..];
    }
    if relro.is_some() {
        return Err(Contradiction("unexpected PT_GNU_RELRO".into()));
    }
    if unwind != frame_header {
        return Err(Contradiction("missing unwind program header".into()));
    }
    if client && replaced.is_some() && !sections.iter().any(|s| s.name.starts_with(b".bald.") && s.size > 0) {
        return Err(Contradiction("empty hosted replacement".into()));
    }
    if !spares.is_empty() && spares != [b".bald.text".as_slice(), b".bald.rodata", b".bald.data"] {
        return Err(Contradiction("incomplete or repeated re-placement loads".into()));
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err(Contradiction("overlapping file ranges in PT_LOADs".into()));
    }
    if !pending.is_empty() || mapped_header.is_none() && !profile.scripted || phdr.is_some() && phdr != mapped_header {
        return Err(Contradiction("unmapped section or incorrect header mapping".into()));
    }
    let base = |name: &[u8]| elf.sections.iter().find(|s| s.flags & 2 != 0 && s.name == name).map(|s| s.addr);
    if text.is_some_and(|addr| base(b".text") != Some(addr)) || data.is_some_and(|addr| base(b".data") != Some(addr)) {
        return Err(Contradiction("wrong requested section address".into()));
    }
    // GNU scripts with neither ENTRY nor a .text output have no entry.
    let absent = profile.implicit_text_entry && base(b".text").is_none() && elf.entry == 0;
    if !shared
        && !absent
        && !sections.iter().any(|s| {
            (if profile.scripted {
                s.flags & 4 != 0
            } else {
                s.name == b".text" || replaced.is_some() && s.name == b".bald.text"
            }) && elf.entry >= s.addr
                && elf.entry - s.addr < s.size
        })
    {
        return Err(Contradiction(
            if profile.scripted { "entry outside executable code" } else { "entry outside .text" }.into(),
        ));
    }
    Ok(())
}

// Only the initial protected sections of a writable load may be rounded
// up to the end of their page. No ordinary writable data can share it.
fn protected_prefix(
    load: &Segment,
    sections: &[&Section<'_>],
    relro: &mut Option<&Segment>,
    dynamic: bool,
    page: u64,
) -> Result<(usize, u64), Error> {
    // A fully protected PLT GOT is allowed only when the client checker
    // verifies eager binding or no lazily written slots are present.
    let relro_end = relro.and_then(|p| p.vaddr.checked_add(p.memsz));
    let protected = |s: &&Section<'_>| {
        matches!(
            s.name,
            b".preinit_array" | b".init_array" | b".fini_array" | b".data.rel.ro" | b".dynamic" | b".got" | b".tdata"
        ) || (s.name == b".got.plt" && (dynamic || s.size == 24) || dynamic && s.name == b".igot")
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
        .checked_next_multiple_of(page)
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
    profile: Profile,
    elf: &Elf<'_>,
    relro: &mut Option<&Segment>,
    padding: Padding<'_>,
) -> Result<(), Error> {
    let Profile { frames, client, .. } = profile;
    let dynamic = elf.kind == 3 || client;
    let header_end = end(p.vaddr, prefix)?;
    let mut cursor = header_end;
    let mut initialized = prefix;
    if sections.is_empty() && (prefix == 0 || p.flags != 4) {
        return Err(Contradiction(format!("unexplained PT_LOAD at {:#x}", p.vaddr)));
    }
    let page = profile.arm_relro.unwrap_or(PAGE);
    let (protected, relro_size) = protected_prefix(p, sections, relro, dynamic, page)?;
    for (index, s) in sections.iter().enumerate() {
        let permissions = match s.name {
            b".text" => 5,
            b".ARM.exidx" if profile.elf32 && s.kind == 0x7000_0001 && s.flags == 0x82 => 4,
            b".init" | b".fini" if !dynamic || client => 5,
            b".iplt" if !dynamic || client => 5,
            b".rela.iplt" if !dynamic => 4,
            b".igot" if !dynamic || client => 6,
            b".stapsdt.base" if !dynamic || client && (s.kind, s.flags, s.size) == (1, 2, 1) => 4,
            b"xray_instr_map" | b"xray_fn_idx" if !profile.elf32 && s.kind == 1 && s.flags == 0x82 => 4,
            b"__patchable_function_entries"
                if !dynamic && !profile.elf32 && s.kind == 1 && matches!(s.flags, 3 | 0x83) =>
            {
                6
            }
            name if client && !profile.elf32 && s.kind == 1 && bald_validate_elf::is_identifier(name) => {
                match s.flags & !0x20_0000 {
                    2 => 4,
                    3 => 6,
                    6 => 5,
                    _ => return Err(Contradiction("invalid named section flags".into())),
                }
            }
            name if !dynamic
                && !profile.elf32
                && s.kind == 1
                && s.flags == 2
                && bald_validate_elf::is_identifier(name) =>
            {
                4
            }
            b".debug_gdb_scripts" if (!dynamic || client) && s.kind == 1 && s.flags == 0x32 => 4,
            bald_validate_elf::properties::TOOLKIT | bald_validate_elf::properties::CRASHPAD if client => 4,
            b".gcc_except_table" | b".note.ABI-tag" | b"rodata.cst32" if !dynamic || client => 4,
            b".rodata" | b".eh_frame" | b".note.gnu.property" | b".note.gnu.build-id" => 4,
            b".gnu.version" | b".gnu.version_d" | b".hash" | b".gnu.hash" | b".dynsym" | b".dynstr" | b".rela.dyn"
            | b".relr.dyn" | b".interp"
                if dynamic =>
            {
                4
            }
            b".gnu.version_r" | b".rela.plt" if dynamic => 4,
            b".plt" | b".plt.sec" | b".plt.got" if dynamic && s.kind == 1 && s.flags == 6 => 5,
            b".dynamic" if dynamic => 6,
            b".tdata" if s.kind == 1 && s.flags == 0x403 => 6,
            b".preinit_array" | b".init_array" | b".fini_array" if !dynamic || client || profile.shared => 6,
            b".got" | b".got.plt" if s.kind == 1 && s.flags == 3 => 6,
            b".data.rel.ro" if s.kind == 1 && s.flags == 3 => 6,
            b".eh_frame_hdr" if frames => 4,
            b".data" | b".bss" => 6,
            _ if profile.scripted && s.kind == 1 && s.flags == 6 => 5,
            _ if profile.scripted && s.kind == 1 && s.flags == 2 => 4,
            _ if profile.scripted && matches!(s.kind, 1 | 8) && s.flags == 3 => 6,
            _ => return Err(Unsupported(format!("allocated section {:?}", String::from_utf8_lossy(s.name)))),
        };
        if let Padding::Hosted(_, _, Some(initial), _) = padding
            && s.name == b".gnu.version_r"
        {
            cursor = initial.after_tables(p, cursor, s)?;
        }
        let align = s.align.max(1);
        // GNU ld may share the header load with data at the next page.
        let after_headers = prefix != 0 && cursor == header_end && s.addr.is_multiple_of(PAGE);
        let after_relro = index != 0 && index == protected;
        // GNU ld places the three reserved lazy PLT words immediately
        // before the RELRO boundary. Every JUMP_SLOT remains writable.
        let lazy_prefix = dynamic
            && after_relro
            && s.name == b".got.plt"
            && s.size > 24
            && end(s.addr, 24)? == end(p.vaddr, relro_size)?;
        let alignment = if after_relro {
            align.max(page)
        } else if after_headers {
            align.max(PAGE)
        } else {
            align
        };
        // .tbss can align the ordinary section following .tdata without
        // consuming load space. The TLS checker verifies its exact start.
        let after_tls = index > 0
            && sections[index - 1].name == b".tdata"
            && elf.sections.iter().any(|bss| {
                bss.name == b".tbss"
                    && bss.addr >= cursor
                    && bss.addr.checked_next_multiple_of(alignment) == Some(s.addr)
            });
        // Both GCC CRT objects contribute an empty eight-aligned clone
        // table between .data and .bss. The separate CRT checker verifies
        // the two input markers and both resulting symbol addresses.
        let after_clone = if let Padding::CloneTable(Some(image)) | Padding::Hosted(image, true, ..) = padding
            && index > 0
            && sections[index - 1].name == b".data"
            && s.name == b".bss"
        {
            let start = end(p.offset, initialized)?;
            let limit = end(p.offset, p.filesz)?;
            if cursor.checked_next_multiple_of(8) != Some(end(p.vaddr, p.filesz)?)
                || image.get(start as usize..limit as usize).is_none_or(|b| b.iter().any(|&v| v != 0))
            {
                return Err(Contradiction("wrong CRT clone table padding".into()));
            }
            cursor.checked_next_multiple_of(alignment.max(8)) == Some(s.addr)
        } else {
            false
        };
        // A shrinking search table can leave unused entries before .eh_frame.
        let placement = if lazy_prefix || frames && !client && s.name == b".eh_frame" {
            s.addr >= cursor && s.addr.is_multiple_of(align)
        } else {
            after_tls || after_clone || cursor.checked_next_multiple_of(alignment) == Some(s.addr)
        };
        let flags = match permissions {
            5 => 6,
            6 => 3,
            _ => 2,
        };
        if !placement || p.flags != permissions || client && s.flags & 7 != flags {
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
            // In fixed-slot incremental PIE each relocation table has
            // another table's worth of spare bytes plus 64 KiB. Check the
            // entire interval, even when it ends the read-only load.
            let reserve = match (padding, s.name) {
                (Padding::Reserved(image) | Padding::Hosted(image, ..), b".rela.dyn" | b".relr.dyn") => {
                    Some((image, 0x10000))
                }
                (Padding::Hosted(image, ..), b".eh_frame_hdr") => Some((image, 0x10000)),
                (Padding::Hosted(image, ..), b".eh_frame") => Some((image, 0x40000)),
                _ => None,
            };
            if let Some((base, remaining)) = profile.relr
                && s.name == b".relr.dyn"
                && s.addr == base
            {
                cursor = end(cursor, remaining)?;
            } else if let Some((image, extra)) = reserve {
                let mut retired_rows = 0;
                let capacity = if s.name == b".eh_frame" && hosted_spares(elf) {
                    hosted::frame_padding(elf, s)?
                } else if let Padding::Hosted(_, _, _, Some(initial)) = padding
                    && s.name == b".eh_frame_hdr"
                {
                    let (remaining, retired) = initial.header_padding(s, image)?;
                    retired_rows = retired;
                    remaining
                } else if let Padding::Hosted(_, _, moved, old) = padding
                    && let Some(initial) = moved.or(old.filter(|_| profile.shared))
                    && s.name == b".rela.dyn"
                {
                    initial.remaining(s, profile.shared)?
                } else {
                    end(s.size, extra)?
                };
                let start = end(s.offset, s.size)?;
                let limit = end(start, capacity)?;
                let start = end(start, retired_rows)?;
                if image.get(start as usize..limit as usize).is_none_or(|b| b.iter().any(|&v| v != 0)) {
                    return Err(Contradiction(format!(
                        "invalid incremental spare after {}",
                        String::from_utf8_lossy(s.name)
                    )));
                }
                cursor = end(cursor, capacity)?;
            }
            // A moved template consumes the end of the original GOT
            // reservation. Its validated suffix can include earlier slots
            // before an immediately adjacent, eagerly bound .got.plt.
            if s.name == b".tdata" {
                cursor = end(cursor, profile.tls_tail)?;
            }
            initialized = cursor - p.vaddr;
            if s.offset != end(p.offset, at)? || initialized > p.filesz {
                return Err(Contradiction(format!("wrong file mapping at {:#x}", s.addr)));
            }
        }
    }
    if frames && !client && p.filesz == p.memsz && initialized <= p.filesz {
        return Ok(()); // Reserved read-only capacity after the frame terminator.
    }
    // A RELRO prefix may include the page tail explicitly in memory
    // and/or on disk, even if only BSS (or nothing) follows.
    let page_tail = protected == sections.len() && p.memsz == relro_size;
    let file_tail = protected != 0 && p.filesz == relro_size;
    // A discarded empty GCC clone table can still align the end of
    // file-backed data. BSS itself must remain entirely zero-filled.
    let marker = matches!(padding, Padding::CloneTable(_) | Padding::Hosted(_, true, ..))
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
fn spare(p: &Segment, s: &Section<'_>, image: &[u8], reserved_rela: bool) -> Result<(), Error> {
    let (permissions, flags, prefix, capacity) = match s.name {
        b".bald.text" => (5, 6, 0, 0x20_0000),
        // An existing .rela.dyn already has independently checked
        // reserve in the main read-only segment.
        b".bald.rodata" if reserved_rela => (4, 2, 0, 0x10_0000),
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

/// Compare Bald's stripped and named forms of the same static incremental
/// image. The caller must independently validate the named form against all
/// inputs and predecessors before using it as a placement witness.
pub fn stripped_pair(named: &[u8], stripped: &[u8]) -> Result<(), Error> {
    let original = bald_validate_elf::parse(named)?;
    let package = bald_validate_elf::parse(stripped)?;
    if original.kind != 2 || original.symbols.is_empty() {
        return Err(Unsupported("expected a named static executable as placement evidence".into()));
    }
    if package.sections.iter().any(|s| s.kind == 2) {
        return Err(Contradiction("stripped executable retains its symbol table".into()));
    }
    // ELF64 e_shoff, e_shnum and e_shstrndx may change. Require a
    // mapped header table at the standard offset, with no unexamined gap.
    if original.phoff != 64 || named[..40] != stripped[..40] || named[48..60] != stripped[48..60] {
        return Err(Contradiction("stripping changed the executable headers".into()));
    }
    // llvm-objcopy compacts the file by shifting extension loads to fill
    // space once used by the symbol table. Verify the new mappings, including
    // every extension's file offset, before comparing their virtual contents.
    // The verified GNU marker can leave up to seven file-backed
    // alignment bytes before BSS. The load comparison below includes them.
    let clone_table =
        original.symbols.iter().any(|s| s.name == b"__TMC_END__" && (s.bind, s.kind, s.vis, s.size) == (1, 1, 2, 0));
    check_static(&package, None, None, Some(stripped), true, clone_table, Some((&original, named)))?;
    let alloc = |s: &&Section<'_>| s.flags & 2 != 0;
    let mut right = package.sections.iter().filter(alloc);
    let same = original.sections.iter().filter(alloc).all(|a| {
        let Some(b) = right.next() else { return false };
        let offset = if a.name.starts_with(b".bald.") { b.offset } else { a.offset };
        Section { offset, ..*a } == *b
    });
    if !same || right.next().is_some() {
        return Err(Contradiction("stripping changed an allocated section".into()));
    }
    let headers = 64 + original.segments.len() * 56;
    let mut file_end = 0;
    for (i, (a, b)) in original.segments.iter().zip(&package.segments).enumerate() {
        let at = 64 + i * 56;
        // Every field except p_offset must agree, including p_paddr.
        if named[at..at + 8] != stripped[at..at + 8]
            || named[at + 16..at + 56] != stripped[at + 16..at + 56]
            || a.offset != b.offset && (a.kind != LOAD || a.offset == 0 || b.offset == 0)
        {
            return Err(Contradiction(format!("stripping changed program header {i}")));
        }
        if a.kind != LOAD || a.filesz == 0 {
            continue;
        }
        if b.offset < file_end {
            return Err(Contradiction("overlapping stripped load ranges".into()));
        }
        file_end = end(b.offset, b.filesz)?;
        // Check unclaimed padding, reserved slots and retired ranges too.
        let skip = if a.offset == 0 { headers as u64 } else { 0 };
        if a.filesz < skip
            || named[(a.offset + skip) as usize..(a.offset + a.filesz) as usize]
                != stripped[(b.offset + skip) as usize..file_end as usize]
        {
            return Err(Contradiction("stripping changed a load segment".into()));
        }
    }
    Ok(())
}
