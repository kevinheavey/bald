//! The names the linker defines at the image's bounds (`_end`,
//! `__bss_start`, `_etext`, `__start_SEC`, ...), as a script expression
//! reads them while the walk lays the image out: `--defsym top=_end+0x1000`,
//! or `count = (__stop_foo - __start_foo) / 8;` in a linker script. GNU ld
//! and lld give them their values there; each is worked out from the
//! output sections as they stand, so the walk's passes converge on the
//! values the finished image gives them.

use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};

/// Where one of those names lies, recomputed on every pass of the walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// The image base: `__ehdr_start`, `__executable_start`, and an absent
    /// init/fini array's bounds.
    Base(u64),
    /// `_edata`: the end of the file-backed image.
    FileBackedEnd,
    /// RISC-V's data end in GNU ld: `FileBackedEnd`, or `__bss_start` when no
    /// writable section has file contents and the data segment starts there.
    DataEnd,
    /// `__bss_start`: `.bss`, else the end of the file-backed image.
    BssStart,
    /// `_etext`: the end of the code.
    ExecEnd,
    /// `_end`: the end of the image, rounded up to this alignment (GNU
    /// ld's default script aligns it to the word size).
    ImageEnd(u64),
    /// `__start_SEC`, or an array's start.
    Start(OutputSectionId),
    /// `__stop_SEC`, or an array's end.
    Stop(OutputSectionId),
    /// `__bss_start` where GNU ld's script puts `.sbss` after it, before
    /// `.bss`: the lower of the two, else the end of the file-backed image.
    SmallBssStart,
    /// GNU ld's Arm `__bss_end__`: `.bss`'s end, rounded up to this word
    /// size, else where the empty or missing `.bss` goes.
    BssEnd(u64),
    /// GNU ld's `__data_start` and RISC-V `__DATA_BEGIN__`: `.data`, or the
    /// section that starts the data segment without one.
    DataBegin,
    /// GNU ld's RISC-V `__SDATA_BEGIN__`: `.sdata`, else `_edata`.
    SdataBegin,
    /// GNU ld's RISC-V `__global_pointer$`, measured from the three above
    /// and the image's end, rounded up to this word size.
    GnuGlobalPointer(u64),
    /// ld.lld's: 0x800 past `.sdata`, or past the image base without one.
    LldGlobalPointer(u64),
    /// The end of the read-only statements GNU ld's default script puts ahead
    /// of a missing `.ARM.exidx`.
    ReadOnlyEnd,
    /// GNU ld's empty `.rela.iplt`: the end of the read-only statements ahead
    /// of it, else of the headers at this image base, rounded up to this power of two.
    IpltPosition(u64, u8),
    /// A value `settled` worked out.
    At(u64),
}

impl Bound {
    /// GNU ld's `__bss_start`; `small`: its script puts `.sbss` behind it.
    fn bss_start(small: bool) -> Self {
        if small { Self::SmallBssStart } else { Self::BssStart }
    }

    /// The bound in a finished image whose `_edata`, unaligned `_end` and headers' end are `ends`.
    /// Section addresses alone do not tell where the default script starts an empty data segment.
    /// Nor where `__bss_start` lies beside a `.bss` that is empty or that `-Tbss` moves: `bss` is that place.
    pub fn settled(self, outsecs: &[OutputSection], ends: (u64, u64, u64), bss: Option<u64>) -> Self {
        let bss = bss.filter(|_| matches!(self, Self::BssStart | Self::SmallBssStart));
        Self::At(bss.unwrap_or_else(|| self.value_with(outsecs, Some(ends))))
    }

    /// The bound's address in `outsecs` as laid out so far.
    pub fn value(self, outsecs: &[OutputSection]) -> u64 {
        self.value_with(outsecs, None)
    }

    /// `value`, from the finished image's `ends` if they are known.
    fn value_with(self, outsecs: &[OutputSection], ends: Option<(u64, u64, u64)>) -> u64 {
        // An empty `.bss` has its place only beside other zero-filled sections.
        let writable_zeros = |output: &OutputSection| {
            output.is_nobits()
                && output.size != 0
                && output.flags & (SHF_ALLOC | SHF_WRITE | SHF_TLS) == SHF_ALLOC | SHF_WRITE
        };
        let kept =
            |id: &OutputSectionId| ends.is_none() || outsecs[*id].size != 0 || outsecs.iter().any(writable_zeros);
        match self {
            Self::FileBackedEnd | Self::DataEnd if let Some((data, ..)) = ends => data,
            Self::ImageEnd(align) if let Some((_, end, _)) = ends => end.next_multiple_of(align.max(1)),
            Self::Base(address) | Self::At(address) => address,
            // `target_order` ranks: `.ARM.exidx` follows 27, `.rela.iplt` 13.
            Self::ReadOnlyEnd => read_only_end(outsecs, 27).unwrap_or_else(|| Self::ExecEnd.value(outsecs)),
            Self::IpltPosition(base, align) => {
                let headers = ends.map_or(base, |(_, _, headers)| headers);
                read_only_end(outsecs, 13).unwrap_or(headers).next_multiple_of(1 << align)
            }
            Self::Start(section) => outsecs[section].addr,
            Self::Stop(section) => {
                let section = &outsecs[section];
                section.addr + section.size
            }
            Self::BssStart => match named(outsecs, b".bss").filter(kept) {
                Some(section) => outsecs[section].addr,
                None => Self::FileBackedEnd.value_with(outsecs, ends),
            },
            Self::ImageEnd(align) => self.end(outsecs).next_multiple_of(align.max(1)),
            Self::DataEnd => match self.last(outsecs) {
                Some(section) if outsecs[section].is_nobits() => outsecs[section].addr,
                Some(section) => Self::Stop(section).value(outsecs),
                None => 0,
            },
            Self::SmallBssStart => match small_bss(outsecs).filter(kept) {
                Some(section) => outsecs[section].addr,
                None => Self::FileBackedEnd.value_with(outsecs, ends),
            },
            Self::BssEnd(word) => match named(outsecs, b".bss").filter(kept) {
                // GNU ld pads only a `.bss` with something in it.
                Some(section) if outsecs[section].size == 0 => outsecs[section].addr,
                Some(section) => Self::Stop(section).value(outsecs).next_multiple_of(word),
                None => Self::FileBackedEnd.value_with(outsecs, ends),
            },
            Self::DataBegin => match data_start(outsecs) {
                Some(section) => outsecs[section].addr,
                None => Self::FileBackedEnd.value_with(outsecs, ends),
            },
            Self::SdataBegin => match named(outsecs, b".sdata") {
                Some(section) => outsecs[section].addr,
                None => Self::DataEnd.value_with(outsecs, ends),
            },
            Self::GnuGlobalPointer(word) => {
                let data = Self::DataBegin.value_with(outsecs, ends).wrapping_add(0x800);
                let end = Self::ImageEnd(word).value_with(outsecs, ends).saturating_sub(0x800);
                Self::SdataBegin.value_with(outsecs, ends).wrapping_add(0x800).min(data.max(end))
            }
            Self::LldGlobalPointer(base) => {
                named(outsecs, b".sdata").map_or(base, |section| outsecs[section].addr).wrapping_add(0x800)
            }
            Self::FileBackedEnd | Self::ExecEnd => self.end(outsecs),
        }
    }

    /// Where the last section the bound measures ends.
    fn end(self, outsecs: &[OutputSection]) -> u64 {
        match self.last(outsecs) {
            Some(section) => outsecs[section].addr + outsecs[section].size,
            None => 0,
        }
    }

    /// The output section the value is relative to, which moves it with
    /// the image (a PIE's or a shared library's): the one it starts or
    /// ends, or for the image base the lowest one.
    pub fn section(self, outsecs: &[OutputSection]) -> Option<OutputSectionId> {
        match self {
            Self::Start(section) | Self::Stop(section) => Some(section),
            Self::Base(_) => allocated(outsecs)
                .min_by_key(|&(index, section)| (section.addr, index))
                .map(|(index, _)| OutputSectionId::from_usize_unchecked(index)),
            Self::BssStart => named(outsecs, b".bss").or_else(|| Self::FileBackedEnd.section(outsecs)),
            Self::FileBackedEnd
            | Self::DataEnd
            | Self::ExecEnd
            | Self::ImageEnd(_)
            | Self::At(_)
            | Self::ReadOnlyEnd
            | Self::IpltPosition(..) => self.last(outsecs),
            Self::SmallBssStart => small_bss(outsecs).or_else(|| Self::FileBackedEnd.section(outsecs)),
            Self::BssEnd(_) => Self::BssStart.section(outsecs),
            Self::DataBegin => data_start(outsecs).or_else(|| Self::FileBackedEnd.section(outsecs)),
            Self::SdataBegin => named(outsecs, b".sdata").or_else(|| Self::DataEnd.section(outsecs)),
            Self::GnuGlobalPointer(_) => Self::SdataBegin.section(outsecs),
            Self::LldGlobalPointer(base) => named(outsecs, b".sdata").or_else(|| Self::Base(base).section(outsecs)),
        }
    }

    /// The section that ends highest among those the bound measures.
    /// `.tbss` takes no address space (its range overlaps what follows it),
    /// so it ends no part of the image, as the segment layout has it.
    fn last(self, outsecs: &[OutputSection]) -> Option<OutputSectionId> {
        if self == Self::DataEnd {
            let end = Self::FileBackedEnd.last(outsecs);
            let writable = end.is_some_and(|section| outsecs[section].flags & SHF_WRITE != 0);
            return if writable { end } else { small_bss(outsecs).or(end) };
        }
        allocated(outsecs)
            .filter(|(_, section)| !(section.flags & SHF_TLS != 0 && section.is_nobits()))
            .filter(|(_, section)| match self {
                Self::FileBackedEnd => !section.is_nobits(),
                Self::ExecEnd => section.flags & SHF_EXECINSTR != 0,
                Self::Base(_)
                | Self::BssStart
                | Self::ImageEnd(_)
                | Self::Start(_)
                | Self::Stop(_)
                | Self::DataEnd
                | Self::SmallBssStart
                | Self::BssEnd(_)
                | Self::DataBegin
                | Self::SdataBegin
                | Self::GnuGlobalPointer(_)
                | Self::LldGlobalPointer(_)
                | Self::ReadOnlyEnd
                | Self::IpltPosition(..)
                | Self::At(_) => true,
            })
            .max_by_key(|&(index, section)| (section.addr + section.size, section.size != 0, index))
            .map(|(index, _)| OutputSectionId::from_usize_unchecked(index))
    }
}

fn allocated(outsecs: &[OutputSection]) -> impl Iterator<Item = (usize, &OutputSection)> {
    outsecs.iter().enumerate().filter(|(_, section)| section.flags & SHF_ALLOC != 0)
}

fn named(outsecs: &[OutputSection], name: &[u8]) -> Option<OutputSectionId> {
    outsecs
        .iter()
        .position(|section| section.flags & SHF_ALLOC != 0 && *section.name == *name)
        .map(OutputSectionId::from_usize_unchecked)
}

/// Where GNU ld's data segment starts: `.data`, else the first writable
/// section its default script puts after `.data`, by the layout's own ranks.
#[cold]
pub fn data_start(outsecs: &[OutputSection]) -> Option<OutputSectionId> {
    const DATA_RANK: u16 = 36;
    let sections = allocated(outsecs).filter(|(_, section)| {
        section.flags & (SHF_WRITE | SHF_TLS) == SHF_WRITE
            && section.script_index().is_none()
            && section.rank >= DATA_RANK
    });
    sections
        .min_by_key(|(_, section)| (section.rank != DATA_RANK, section.addr))
        .map(|(index, _)| OutputSectionId::from_usize_unchecked(index))
}

/// Where the last read-only section up to `rank` ends.
#[cold]
fn read_only_end(outsecs: &[OutputSection], rank: u16) -> Option<u64> {
    let sections = allocated(outsecs)
        .filter(|(_, section)| section.flags & SHF_WRITE == 0 && section.rank <= rank && section.size != 0);
    sections.map(|(_, section)| section.addr + section.size).max()
}

/// The lower of `.sbss` and `.bss`.
fn small_bss(outsecs: &[OutputSection]) -> Option<OutputSectionId> {
    let sections = [b".sbss".as_slice(), b".bss"].into_iter().filter_map(|name| named(outsecs, name));
    sections.min_by_key(|&section| outsecs[section].addr)
}

/// Whether GNU ld's default script has `__bss_start` ahead of `.sbss`.
fn small_bss_follows_start(arch: bald_elf_types::Arch) -> bool {
    arch.is_riscv() || arch.is_loongarch() || arch.is_sh4() || arch == bald_elf_types::Arch::Ppc32
}

/// The bound `name` names, if the linker defines it: `base` is the image
/// base. `__start_SEC`/`__stop_SEC` need an allocated output section `SEC`.
pub fn bound(name: &[u8], outsecs: &[OutputSection], base: u64) -> Option<Bound> {
    let array = |section: &[u8], end: bool| {
        Some(match named(outsecs, section) {
            Some(section) if end => Bound::Stop(section),
            Some(section) => Bound::Start(section),
            None => Bound::Base(base),
        })
    };
    match name {
        b"__ehdr_start" | b"__executable_start" => Some(Bound::Base(base)),
        b"_TLS_MODULE_BASE_" => allocated(outsecs)
            .filter(|(_, s)| s.flags & SHF_TLS != 0)
            .min_by_key(|(_, s)| s.addr)
            .map(|(i, _)| Bound::Start(OutputSectionId::from_usize_unchecked(i))),
        b"_edata" | b"edata" => Some(Bound::FileBackedEnd),
        b"__bss_start" => Some(Bound::BssStart),
        b"_etext" | b"etext" | b"__etext" => Some(Bound::ExecEnd),
        b"_end" | b"end" => Some(Bound::ImageEnd(1)),
        name if let Some((section, end)) = bald_elf_types::array_bound(name) => array(section, end),
        _ => {
            if let Some(section) = name.strip_prefix(b"__start_") {
                named(outsecs, section).map(Bound::Start)
            } else {
                let section = name.strip_prefix(b"__stop_")?;
                named(outsecs, section).map(Bound::Stop)
            }
        }
    }
}

/// Empty default descriptions keep their query alignment independently of the
/// nonzero internal placement alignment and real backend producer metadata.
pub fn alignment(output: &OutputSection, made: Option<u64>, gnu_default: bool) -> u64 {
    if gnu_default
        && output.size == 0
        && !output.inputs.any()
        && let Some(align) = output.backend_metadata.description_alignment()
    {
        align
    } else if let Some(made) = made.filter(|_| output.size == 0) {
        made.max(output.align)
    } else {
        output.align
    }
}

/// Whether `script` runs instead of GNU ld's default script, whose symbols
/// are then undefined unless the script assigns them.
fn replaces_default(script: &bald_script_sections::Sections) -> bool {
    !script.default_precedes
        && script.insert().is_none()
        && script.commands().iter().any(|command| matches!(command, bald_script_sections::Command::Output(_)))
}

/// The names some targets' default scripts add (`__bss_end__`, `__DATA_BEGIN__`,
/// `__global_pointer$`, ...), which `--defsym x=__global_pointer$+4` may read
/// whether or not an object does, as `(TLS, dynamic, shared, PIC)` links define them.
pub fn target_symbols(
    outsecs: &[OutputSection],
    base: u64,
    script: Option<&bald_script_sections::Sections>,
    arch: bald_elf_types::Arch,
    (tls, dynamic, shared, pic): (bool, bool, bool, bool),
) -> Vec<(Vec<u8>, Bound)> {
    let Some(script) = script else { return Vec::new() };
    let policy = bald_elf_reserved_symbols::Policy { arch: Some(arch), lld: script.lld, standard: true, tls };
    let names = script.symbol_refs().into_iter().filter(|name| policy.defines_image(name, dynamic, shared, pic));
    names.filter_map(|name| Some((name.to_vec(), target_symbol(name, outsecs, base, script, arch)?))).collect()
}

fn target_symbol(
    name: &[u8],
    outsecs: &[OutputSection],
    base: u64,
    script: &bald_script_sections::Sections,
    arch: bald_elf_types::Arch,
) -> Option<Bound> {
    // GNU ld's Arm script keeps `.rela.iplt` behind the `.rel.iplt` records.
    let rela_start_is_end = !script.lld && arch.is_arm();
    let made = |section: &[u8], end: bool| {
        named(outsecs, section).map(|id| if end { Bound::Stop(id) } else { Bound::Start(id) })
    };
    let made = match name {
        b"__rela_iplt_start" | b"__rela_iplt_end" | b"__rel_iplt_start" | b"__rel_iplt_end" => {
            let end = name.ends_with(b"_end") || rela_start_is_end && name == b"__rela_iplt_start";
            made(b".rela.iplt", end).or_else(|| made(b".rel.iplt", end))
        }
        b"__exidx_start" | b"__exidx_end" => made(b".ARM.exidx", name.ends_with(b"_end")),
        _ => None,
    };
    if made.is_some() && (script.lld || !replaces_default(script)) {
        return made;
    }
    if script.lld {
        return match name {
            b"__global_pointer$" => Some(Bound::LldGlobalPointer(base)),
            b"__exidx_start" | b"__exidx_end" if replaces_default(script) => None,
            b"__exidx_start" | b"__exidx_end" => Some(named(outsecs, b".text").map_or(Bound::Base(base), Bound::Start)),
            b"__rela_iplt_start" | b"__rela_iplt_end" | b"__rel_iplt_start" | b"__rel_iplt_end" => {
                Some(Bound::Base(base))
            }
            _ => None,
        };
    }
    if replaces_default(script) {
        return None;
    }
    let small = small_bss_follows_start(arch);
    match name {
        b"__global_pointer$" => Some(Bound::GnuGlobalPointer(arch.word_size())),
        b"__exidx_start" | b"__exidx_end" => Some(Bound::ReadOnlyEnd),
        b"__rela_iplt_start" | b"__rela_iplt_end" | b"__rel_iplt_start" | b"__rel_iplt_end" => {
            Some(Bound::IpltPosition(base, if arch == bald_elf_types::Arch::X86_64 { 3 } else { 0 }))
        }
        b"__data_start" | b"__DATA_BEGIN__" => Some(Bound::DataBegin),
        b"__SDATA_BEGIN__" => Some(Bound::SdataBegin),
        b"__bss_start__" => Some(Bound::bss_start(small)),
        b"__bss_end__" | b"_bss_end__" => Some(Bound::BssEnd(arch.word_size())),
        b"__end__" | b"__BSS_END__" => Some(Bound::ImageEnd(arch.word_size())),
        b"__tdata_start" => named(outsecs, b".tdata").map(Bound::Start),
        b"__sbss_start" | b"___sbss_start" => named(outsecs, b".sbss").map(Bound::Start),
        b"__sbss_end" | b"___sbss_end" => named(outsecs, b".sbss").map(Bound::Stop),
        _ => None,
    }
}

/// INSERT BEFORE .bss follows _edata, so its own initialized bytes are later.
pub fn for_script(
    name: &[u8],
    outputs: &[OutputSection],
    base: u64,
    script: &bald_script_sections::Sections,
    arch: bald_elf_types::Arch,
    order: &[OutputSectionId],
) -> Option<Bound> {
    // A replacing script places the headers itself, so the image base is no
    // stand-in for them. GNU ld reads both names as undefined there: it
    // defines `__ehdr_start` after the script, `__executable_start` only in
    // its default script.
    if !script.lld && matches!(name, b"__ehdr_start" | b"__executable_start") && replaces_default(script) {
        return None;
    }
    let original = match name {
        b"__dso_handle" if script.lld => Bound::Base(base),
        _ => bound(name, outputs, base)?,
    };
    if script.lld {
        return Some(match original {
            // LLD chooses the last read-only LOAD in output order, including
            // non-executable sections, rather than an address maximum.
            Bound::ExecEnd => order
                .iter()
                .rev()
                .copied()
                .find(|id| {
                    let section = &outputs[*id];
                    section.flags & (SHF_ALLOC | SHF_WRITE) == SHF_ALLOC
                        && section.size != 0
                        && !(section.flags & SHF_TLS != 0 && section.is_nobits())
                })
                .map_or(Bound::Base(base), Bound::Stop),
            Bound::BssStart if arch.is_riscv() => named(outputs, b".sbss").map_or(original, Bound::Start),
            Bound::Base(_)
            | Bound::FileBackedEnd
            | Bound::BssStart
            | Bound::ImageEnd(_)
            | Bound::Start(_)
            | Bound::Stop(_)
            | Bound::DataEnd
            | Bound::SmallBssStart
            | Bound::BssEnd(_)
            | Bound::DataBegin
            | Bound::SdataBegin
            | Bound::GnuGlobalPointer(_)
            | Bound::LldGlobalPointer(_)
            | Bound::ReadOnlyEnd
            | Bound::IpltPosition(..)
            | Bound::At(_) => original,
        });
    }
    let follows_edata = |section: &[u8], after: bool| {
        let rank = bald_layout_insert_contract::default_order(section, 0, 0);
        let data1 = bald_layout_insert_contract::default_order(b".data1", 0, 0);
        rank > data1 || rank == data1 && after
    };
    // GNU ld's default script, where it runs, aligns `_end` to the word
    // size, as the image's own `_end` is.
    if original == Bound::ImageEnd(1) && (script.default_precedes || script.insert().is_some()) {
        return Some(Bound::ImageEnd(arch.word_size()));
    }
    if original == Bound::BssStart {
        return Some(Bound::bss_start(small_bss_follows_start(arch)));
    }
    // Sections an INSERT puts behind `_edata`, or a positional script behind the default one.
    let behind = |output: &OutputSection| {
        output.script_index().is_some_and(|ci| {
            bald_script_inserts::groups_at(script, ci)
                .any(|(_, insert, _)| follows_edata(insert.anchor_bytes(), insert.after()))
        })
    };
    if original != Bound::FileBackedEnd || !allocated(outputs).any(|(_, output)| behind(output)) {
        return Some(original);
    }
    Some(
        allocated(outputs)
            .filter(|(_, output)| !output.is_nobits() && !behind(output))
            .max_by_key(|(i, output)| (output.addr + output.size, *i))
            .map_or(Bound::Base(base), |(i, _)| Bound::Stop(OutputSectionId::from_usize_unchecked(i))),
    )
}
