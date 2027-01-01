//! The default GNU layout: no script, chosen address, unpaged output or `-z noseparate-code`.
//! `bald_layout_builtin_segments::layout` handles all of those in a loop that agrees with this one.
use super::{Pages, Step, place_label, relro};
use bald_args_elf::Magic;
use bald_arithmetic::checked_align_up_pow2 as checked_align_up;
use bald_elf_types::SHF_TLS;
use bald_failure::Failure;
use bald_layout_control::SeparateCode;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_layout_user_placement::next_segment_start;

pub struct Rules {
    pub pages: Pages,
    pub separate: SeparateCode,
    pub relro: bool,
    /// The bytes of a lazy GOT's header.
    pub lazy: u64,
    /// The section that GNU ld pads to whole words.
    pub bss: Option<usize>,
    pub word: u64,
    /// The first LOAD does not map the headers.
    pub apart: bool,
}

/// How RELRO treats a section.
#[derive(Clone, Copy)]
pub struct Traits {
    pub relro: bool,
    /// Lazy binding writes to the section, except for its header.
    pub lazy: bool,
}

/// What does not fit in the address space.
#[derive(Debug)]
pub enum Overflow {
    Load,
    /// By index.
    Section(usize),
}

/// The end of what is placed so far, in memory and in the file.
pub struct Cursor {
    pub address: u64,
    pub offset: u64,
    pub relro_start: Option<u64>,
    pub relro_end: u64,
}

/// What the sections of one LOAD pass on to the next.
struct Within {
    address: u64,
    offset: u64,
    relro: bool,
    wrote: bool,
    tbss: Option<u64>,
}

/// The section that GNU ld pads: the first `.bss` with memory, unless `word` is zero.
pub fn padded_bss(outsecs: &[OutputSection], word: u64) -> Option<usize> {
    if word == 0 {
        return None;
    }
    let mut index = 0;
    while index < outsecs.len() {
        let section = &outsecs[index];
        if section.size != 0 && is_bss(&section.name) {
            return Some(index);
        }
        index += 1;
    }
    None
}

fn is_bss(name: &[u8]) -> bool {
    matches!(name, b".bss")
}

/// Give every LOAD and its sections places after the headers, which end at the cursor. The first
/// LOAD maps the headers too, or they get a LOAD of their own. `base` moves down to a page boundary.
pub fn layout_with_headers(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    segments: &mut Vec<Segment>,
    base: &mut u64,
    at: &mut Cursor,
    rules: &Rules,
    now: bool,
) -> Result<(), Overflow> {
    let skew = rules.pages.load.offset(*base);
    *base -= skew;
    at.offset += skew;
    let headers = at.offset;
    let traits = |section: &OutputSection| Traits {
        relro: relro::in_relro_for(section, now, false),
        lazy: relro::has_lazy_header(section),
    };
    layout(outsecs, order, segments, *base, at, rules, &traits)?;
    if rules.apart {
        segments.insert(0, header_load(*base, headers));
    }
    Ok(())
}

pub fn layout(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    segments: &mut [Segment],
    base: u64,
    at: &mut Cursor,
    rules: &Rules,
    traits: &impl Fn(&OutputSection) -> Traits,
) -> Result<(), Overflow> {
    let mut previous = None;
    let mut index = 0;
    while index < segments.len() {
        let segment = &mut segments[index];
        load(outsecs, order, segment, (base, previous), at, rules, traits)?;
        previous = Some(segment.flags);
        index += 1;
    }
    Ok(())
}

fn load(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    segment: &mut Segment,
    (base, previous): (u64, Option<u32>),
    at: &mut Cursor,
    rules: &Rules,
    traits: &impl Fn(&OutputSection) -> Traits,
) -> Result<(), Overflow> {
    let first = outsecs[order[segment.first].index()].align;
    let widest = widest(outsecs, order, segment.first, segment.last);
    let start = open(at, (base, previous), segment.flags, (first, widest), rules);
    let (address, offset) = start.ok_or(Overflow::Load)?;
    let mut within = Within { address, offset, relro: false, wrote: false, tbss: None };
    sections(outsecs, order, (segment.first, segment.last), &mut within, at, rules, traits)?;
    close(segment, widest, &within, at, rules).map_err(|_| Overflow::Load)
}

/// Place the sections of a LOAD.
fn sections(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    (first, last): (usize, usize),
    within: &mut Within,
    at: &mut Cursor,
    rules: &Rules,
    traits: &impl Fn(&OutputSection) -> Traits,
) -> Result<(), Overflow> {
    let mut position = first;
    while position <= last {
        let id = order[position].index();
        let section = &mut outsecs[id];
        let found = traits(section);
        if place(section, rules.bss == Some(id), found, within, at, rules).is_err() {
            return Err(Overflow::Section(id));
        }
        position += 1;
    }
    Ok(())
}

/// The extent of a LOAD whose sections are placed.
fn close(segment: &mut Segment, widest: u64, within: &Within, at: &mut Cursor, rules: &Rules) -> Result<(), Failure> {
    let end = if within.relro { rules.pages.relro.checked_align_up(at.address) } else { Some(at.address) };
    at.address = end.ok_or(Failure::DoesNotFit)?;
    segment.vaddr = within.address;
    segment.paddr = within.address;
    segment.offset = within.offset;
    segment.filesz = at.offset - within.offset;
    segment.memsz = at.address - within.address;
    let aligned = within.address.wrapping_sub(within.offset) & (widest - 1) == 0;
    segment.align = if aligned { widest } else { rules.pages.load.get() };
    Ok(())
}

/// The largest alignment of the sections of a LOAD.
fn widest(outsecs: &[OutputSection], order: &[OutputSectionId], first: usize, last: usize) -> u64 {
    let mut widest = 1;
    let mut position = first;
    while position <= last {
        widest = widest.max(outsecs[order[position].index()].align);
        position += 1;
    }
    widest
}

/// The address and file offset of a LOAD that follows one with the flags
/// `previous`. The cursors move to its first section.
fn open(
    at: &mut Cursor,
    (base, previous): (u64, Option<u32>),
    flags: u32,
    aligns: (u64, u64),
    rules: &Rules,
) -> Option<(u64, u64)> {
    if previous.is_none() && !rules.apart {
        return Some((base, 0));
    }
    let start = settle(follow(at, previous, flags, rules)?, aligns, rules.pages.load.get())?;
    (at.address, at.offset) = start;
    Some(start)
}

/// The first pages after what is placed so far.
fn follow(at: &Cursor, previous: Option<u32>, flags: u32, rules: &Rules) -> Option<(u64, u64)> {
    let page = rules.pages.load;
    match previous {
        Some(previous) => next_segment_start(rules.separate, previous, flags, at.address, at.offset, page.get()),
        None => Some((page.checked_align_up(at.address)?, page.checked_align_up(at.offset)?)),
    }
}

/// Align the start of a LOAD for its first section, and its file offset for the widest one.
fn settle((address, offset): (u64, u64), (first, widest): (u64, u64), page: u64) -> Option<(u64, u64)> {
    let aligned = checked_align_up(address, first)?;
    let skipped = if first <= page { aligned - address } else { 0 };
    let offset = offset.checked_add(skipped)?;
    let skew = if widest > page { aligned.wrapping_sub(offset) & (widest - 1) } else { 0 };
    Some((aligned, offset.checked_add(skew)?))
}

/// Place one section of a LOAD at the cursors and move them past it.
fn place(
    section: &mut OutputSection,
    bss: bool,
    traits: Traits,
    within: &mut Within,
    at: &mut Cursor,
    rules: &Rules,
) -> Result<(), Failure> {
    let relro = rules.relro && traits.relro;
    let reserved = if traits.lazy { lazy_header(section, rules.lazy) } else { 0 };
    let extends = reserve(reserved, within, at, rules).ok_or(Failure::DoesNotFit)?;
    let size = if bss { whole_words(section, at.address, rules.word) } else { Some(section.size) };
    section.size = size.ok_or(Failure::DoesNotFit)?;
    place_label(
        Step {
            section: &mut *section,
            magic: Magic::Normal,
            page: rules.pages.relro,
            relro,
            segment_address: within.address,
            segment_offset: within.offset,
            address: &mut at.address,
            offset: &mut at.offset,
            relro_start: &mut at.relro_start,
            relro_end: &mut at.relro_end,
            previous_relro: &mut within.relro,
            wrote_writable: &mut within.wrote,
            tbss_cursor: &mut within.tbss,
        },
        false,
    )?;
    let address = past_tbss(section, at.address).ok_or(Failure::DoesNotFit)?;
    let protected = if within.relro && at.relro_end == at.address { address } else { at.relro_end };
    at.address = address;
    (at.relro_start, at.relro_end) = if extends {
        (Some(at.relro_start.unwrap_or(section.addr)), section.addr + reserved)
    } else {
        (at.relro_start, protected)
    };
    Ok(())
}

/// Move the cursors so that `reserved` bytes end on a protection boundary.
/// Returns whether they are part of the RELRO range.
fn reserve(reserved: u64, within: &mut Within, at: &mut Cursor, rules: &Rules) -> Option<bool> {
    if reserved == 0 {
        return Some(false);
    }
    let extends = at.relro_start.is_none() || within.relro && at.relro_end == at.address;
    rules.pages.lazy_got(&mut at.address, &mut at.offset, reserved).ok()?;
    within.relro = false;
    Some(extends)
}

/// Where the next section can start. `.tbss` overlays what follows, but still aligns it.
fn past_tbss(section: &OutputSection, address: u64) -> Option<u64> {
    if section.flags & SHF_TLS != 0 && section.is_nobits() {
        checked_align_up(address, section.align)
    } else {
        Some(address)
    }
}

/// The bytes at the start of a lazy GOT that RELRO still protects.
pub fn lazy_header(section: &OutputSection, header: u64) -> u64 {
    if header != 0 && section.size >= header && header.is_multiple_of(section.align.max(1)) { header } else { 0 }
}

/// The size with which a section that starts at or after `address` ends on a whole word.
fn whole_words(section: &OutputSection, address: u64, word: u64) -> Option<u64> {
    let start = checked_align_up(address, section.align)?;
    Some(checked_align_up(start.checked_add(section.size)?, word)? - start)
}

/// The LOAD of headers that no section shares.
pub fn header_load(base: u64, size: u64) -> Segment {
    Segment {
        flags: bald_elf_types::PF_R,
        first: 1,
        last: 0,
        vaddr: base,
        paddr: base,
        offset: 0,
        filesz: size,
        memsz: size,
        align: 0,
    }
}
