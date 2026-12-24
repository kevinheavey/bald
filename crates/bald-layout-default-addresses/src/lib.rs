//! The addresses of a GNU link without a linker script, chosen addresses or unpaged output.
//! `bald_layout_assign_addresses::assign_addresses` handles the others, and gives the same result here.
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::SHF_ALLOC;
use bald_layout_builtin_step::Pages;
use bald_layout_builtin_step::plain::{self, Cursor, Rules, layout_with_headers, padded_bss};
use bald_layout_builtin_step::relro::file_offset;
use bald_layout_control::SeparateCode;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_layout_segments::omit_empty_loads;

pub struct Options {
    pub base: u64,
    /// The size of the ELF and program headers.
    pub headers: u64,
    pub pages: Pages,
    pub separate: SeparateCode,
    pub relro: bool,
    /// The bytes of a lazy GOT's header.
    pub lazy: u64,
    /// The size to which GNU ld pads `.bss`.
    pub word: u64,
    /// The first LOAD does not map the headers.
    pub apart: bool,
    pub now: bool,
}

/// What decides the `Options` of a link.
pub struct Link {
    pub base: u64,
    pub headers: u64,
    /// The maximum page size, and the page size for RELRO.
    pub page: u64,
    pub relro_page: u64,
    pub separate: SeparateCode,
    pub relro: bool,
    pub now: bool,
    /// The bytes that a GOT reserves for lazy binding.
    pub reserved: u64,
    pub word: u64,
    pub apart: bool,
}

/// The options of a link, unless `bald_layout_builtin_reuse::gaps` may split LOADs around a section that is aligned to more than a page.
pub fn options(link: &Link, outsecs: &[OutputSection]) -> Option<Options> {
    let mut index = 0;
    while index < outsecs.len() {
        let section = &outsecs[index];
        if section.align > link.page && section.size != 0 && section.flags & SHF_ALLOC != 0 {
            return None;
        }
        index += 1;
    }
    let load = Pow2Alignment::new(link.page)?;
    let relro = Pow2Alignment::new(link.relro_page)?;
    Some(Options {
        base: link.base,
        headers: link.headers,
        pages: Pages { load, relro },
        separate: link.separate,
        relro: link.relro,
        lazy: if link.now || !link.relro { 0 } else { link.reserved },
        word: link.word,
        apart: link.apart,
        now: link.now,
    })
}

/// Where everything went, besides the sections.
pub struct Addresses {
    /// The lowest address, a page boundary.
    pub base: u64,
    pub segments: Vec<Segment>,
    /// The end of memory and of the file.
    pub memory: u64,
    pub file: u64,
    pub relro: Relro,
}

/// The range that RELRO protects, or an empty one.
pub struct Relro {
    pub address: u64,
    pub offset: u64,
    pub size: u64,
}

/// What does not fit.
#[derive(Debug)]
pub enum Overflow {
    Headers,
    Memory(plain::Overflow),
    /// The index of a section that the link does not load, and where the file ended before it.
    File(usize, u64),
}

/// Give the sections and the LOADs their addresses and file offsets.
pub fn assign(
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    mut segments: Vec<Segment>,
    options: &Options,
) -> Result<Addresses, Overflow> {
    let Some(address) = options.base.checked_add(options.headers) else { return Err(Overflow::Headers) };
    let mut base = options.base;
    let mut at = Cursor { address, offset: options.headers, relro_start: None, relro_end: 0 };
    let rules = Rules {
        pages: options.pages,
        separate: options.separate,
        relro: options.relro,
        lazy: options.lazy,
        bss: padded_bss(outsecs, options.word),
        word: options.word,
        apart: options.apart,
    };
    if let Err(overflow) = layout_with_headers(outsecs, order, &mut segments, &mut base, &mut at, &rules, options.now) {
        return Err(Overflow::Memory(overflow));
    }
    omit_empty_loads(&mut segments, outsecs, order, &mut at.offset, options.headers);
    // No two of these LOADs share a page.
    let Some((address, size)) = protected(&at, options) else { return Err(Overflow::Memory(plain::Overflow::Load)) };
    let relro = Relro { address, offset: file_offset(outsecs, address, base).get(), size };
    let mut file = at.offset;
    if let Err(id) = bald_layout_unloaded::place(outsecs, order, &mut file) {
        return Err(Overflow::File(id, file));
    }
    Ok(Addresses { base, segments, memory: at.address, file, relro })
}

/// The address and size of the range that RELRO protects.
fn protected(at: &Cursor, options: &Options) -> Option<(u64, u64)> {
    match at.relro_start {
        Some(start) if options.relro => Some((start, options.pages.relro.checked_align_up(at.relro_end)? - start)),
        _ => Some((0, 0)),
    }
}
