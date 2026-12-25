//! The sections that RELRO protects.
use bald_address_domains::FileOffset;
use bald_elf_types::{
    SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOBITS, SHT_PREINIT_ARRAY,
};
use bald_layout_merge_types::OutputSection;

/// Whether lazy binding writes to a linker-made `.got.plt`, whose header RELRO can still protect.
pub fn has_lazy_header(section: &OutputSection) -> bool {
    let name: &[u8] = &section.name;
    matches!(name, b".got.plt")
        && section.script_index().is_none()
        && section.inputs.lazy_binding_slots()
        && section.sh_type != SHT_NOBITS
}

/// The sections that RELRO protects in any mode, by name.
pub fn is_relro(name: &[u8], flags: u64, now: bool) -> bool {
    flags & SHF_TLS != 0
        || matches!(
            name,
            b".preinit_array"
                | b".init_array"
                | b".fini_array"
                | b".ctors"
                | b".dtors"
                | b".jcr"
                | b".dynamic"
                | b".got"
                | b".toc"
                | b".data.rel.ro"
                | b".bss.rel.ro"
        )
        || (now
            && (matches!(name, b".got.plt")
                || (matches!(name, b".plt" | b".iplt") && flags & (SHF_WRITE | SHF_EXECINSTR) == SHF_WRITE)))
}

/// Whether RELRO protects a section. LLD protects others than GNU ld.
pub fn in_relro_for(section: &OutputSection, now: bool, lld: bool) -> bool {
    if !stays_after_startup(section, now) {
        return false;
    }
    let ranked = section.rank == 34;
    if is_relro(&section.name, section.flags, now) {
        return lld || ranked || !toc(&section.name);
    }
    if lld {
        return protected_by_type(section.sh_type) || late(&section.name, ranked) || eh_frame(&section.name);
    }
    late(&section.name, now || ranked) || gnu_only(&section.name, ranked, section.inputs.lazy_binding_slots())
}

/// Whether a section is writable memory that only relocation and startup code change.
fn stays_after_startup(section: &OutputSection, now: bool) -> bool {
    if section.flags & SHF_WRITE == 0 {
        return false;
    }
    if section.flags & SHF_TLS != 0 && section.is_nobits() {
        return false;
    }
    now || !section.inputs.lazy_binding_slots()
}

fn toc(name: &[u8]) -> bool {
    matches!(name, b".toc" | b".got2")
}

fn eh_frame(name: &[u8]) -> bool {
    matches!(name, b".eh_frame")
}

fn protected_by_type(sh_type: u32) -> bool {
    matches!(sh_type, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY)
}

/// The slots of ifuncs.
fn late(name: &[u8], protected: bool) -> bool {
    match name {
        b".igot" | b".igot.plt" => protected,
        _ => false,
    }
}

fn gnu_only(name: &[u8], ranked: bool, lazy: bool) -> bool {
    match name {
        b".opd" | b".toc1" | b".got2" => ranked,
        b".got.plt" => !lazy,
        _ => false,
    }
}

/// What `linked_rank` needs to know about the link.
#[derive(Clone, Copy)]
pub struct RankRules {
    pub lld: bool,
    pub now: bool,
    pub scripted: bool,
    pub ppc64: bool,
    pub ppc32: bool,
    pub aarch64: bool,
}

/// Moves sections in or out of the RELRO run (rank 34) where the target or the options ask for it, and stored `.bss` to the end.
pub fn linked_rank(rank: u32, name: &[u8], flags: u64, sh_type: u32, rules: RankRules) -> u32 {
    // AArch64 small-PIC loads use unsigned 15-bit Page(GOT) offsets.
    // IFUNC slots resolve at startup even for lazy PLTs; keep .igot near .got in RELRO.
    if rules.aarch64 && matches!(name, b".igot" | b".igot.plt") {
        return 34;
    }
    if rules.lld {
        return rank;
    }
    if flags & (SHF_ALLOC | SHF_WRITE) == SHF_ALLOC | SHF_WRITE {
        if rules.now && matches!(name, b".igot" | b".igot.plt" | b".iplt") {
            return 34;
        }
        if rules.ppc64 && !rules.scripted && sh_type != SHT_NOBITS && ppc64_table(name) {
            return 34;
        }
    }
    if rank == 34 && foreign_table(name, rules) {
        return 37;
    }
    stored_bss(rank, name)
}

/// GNU ld puts `.bss` after all other data even if an input has bytes for it. A program that clears
/// memory from `__bss_start` to `_end` would lose data that follows.
fn stored_bss(rank: u32, name: &[u8]) -> u32 {
    if rank == 37 && matches!(name, b".bss") { 40 } else { rank }
}

pub fn ppc64_table(name: &[u8]) -> bool {
    matches!(name, b".opd" | b".toc1" | b".tocbss")
}

/// A table that only another PowerPC target protects.
fn foreign_table(name: &[u8], rules: RankRules) -> bool {
    match name {
        b".toc" => !rules.ppc64,
        b".got2" => !rules.ppc32,
        _ => false,
    }
}

/// Where the RELRO range starts in the file. Zero-filled memory has no place there, so its distance
/// from the image base stands in.
pub fn file_offset(outsecs: &[OutputSection], start: u64, base: u64) -> FileOffset {
    let mut next = 0;
    while next < outsecs.len() {
        let section = &outsecs[next];
        if section.flags & SHF_ALLOC != 0
            && !section.is_nobits()
            && section.addr <= start
            && start < section.addr + section.size
        {
            return section.offset + (start - section.addr);
        }
        next += 1;
    }
    FileOffset::new(start.saturating_sub(base))
}
