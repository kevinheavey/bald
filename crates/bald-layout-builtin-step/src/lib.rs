pub mod plain;
pub mod relro;
use bald_address_domains::{FileOffset, Lma};
use bald_args_elf::Magic;
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{SHF_TLS, SHF_WRITE};
use bald_failure::Failure;
use bald_layout_merge_types::OutputSection;

/// LOAD congruence and the protection boundary may use different page sizes.
#[derive(Clone, Copy)]
pub struct Pages {
    pub load: Pow2Alignment,
    pub relro: Pow2Alignment,
}

impl Pages {
    /// Place the reserved GOT words immediately below the first possible
    /// protection boundary. Advance both cursors by the same file padding.
    #[inline(always)]
    pub fn lazy_got(self, address: &mut u64, offset: &mut u64, prefix: u64) -> Result<(), &'static str> {
        let end = address
            .checked_add(prefix)
            .and_then(|end| self.relro.checked_align_up(end))
            .ok_or("lazy GOT header address overflows")?;
        let start = end - prefix;
        *offset = offset.checked_add(start - *address).ok_or("lazy GOT header file offset overflows")?;
        *address = start;
        Ok(())
    }
}

pub struct Step<'a> {
    pub section: &'a mut OutputSection,
    pub magic: Magic,
    pub page: Pow2Alignment,
    pub relro: bool,
    pub segment_address: u64,
    pub segment_offset: u64,
    pub address: &'a mut u64,
    pub offset: &'a mut u64,
    pub relro_start: &'a mut Option<u64>,
    pub relro_end: &'a mut u64,
    pub previous_relro: &'a mut bool,
    pub wrote_writable: &'a mut bool,
    /// The end of the segment's last TLS NOBITS section: each one follows the
    /// previous (`.tbss` then a custom `"awT",@nobits` section), while the
    /// address the segment's other sections take does not advance past them.
    pub tbss_cursor: &'a mut Option<u64>,
}

/// The file positions of `size` bytes mapped at `address`.
#[inline]
fn file_range(s: &Step<'_>, address: u64, size: u64) -> Option<(u64, u64)> {
    let after = s.offset.checked_add(address - *s.address)?;
    let mapped = s.segment_offset.checked_add(address.checked_sub(s.segment_address)?)?;
    let start = after.max(mapped);
    Some((start, start.checked_add(size)?))
}

/// Place one section at the cursors, then move them past it. On overflow
/// neither changes. A removed GNU output still supplies an aligned address
/// to its input labels, but leaves the cursors alone.
pub fn place_label(s: Step<'_>, removed: bool) -> Result<(), Failure> {
    let alignment = Pow2Alignment::new(s.section.align).ok_or(Failure::DoesNotFit)?;
    let nobits = s.section.is_nobits();
    let size = s.section.size;
    // GNU's unpaged data transition keeps dot's within-page offset.
    let first_data = s.magic == Magic::NMagic && !*s.wrote_writable && s.section.flags & SHF_WRITE != 0 && size != 0;
    let gap = if first_data && s.page.offset(*s.address) != 0 { s.page.get() } else { 0 };
    let dot = s.address.checked_add(gap).ok_or(Failure::DoesNotFit)?;
    let tbss = nobits && s.section.flags & SHF_TLS != 0;
    if tbss {
        let address = alignment.checked_align_up(s.tbss_cursor.unwrap_or(dot)).ok_or(Failure::DoesNotFit)?;
        let end = address.checked_add(size).ok_or(Failure::DoesNotFit)?;
        s.section.addr = address;
        s.section.lma = Lma::at_vma(address);
        s.section.offset = FileOffset::new(*s.offset);
        if !removed {
            *s.tbss_cursor = Some(end);
        }
        return Ok(());
    }
    let relro = s.relro && (size > 0 || *s.previous_relro);
    let leaves = *s.previous_relro && !relro;
    let start = if leaves { s.page.checked_align_up(dot) } else { Some(dot) }.ok_or(Failure::DoesNotFit)?;
    let protected = if leaves && *s.relro_end == dot { start } else { *s.relro_end };
    // A relative INSERT alignment can leave mapped padding inside the
    // same uninterrupted RELRO run. A separately placed LOAD resets the
    // run and still must not extend RELRO across an unmapped gap.
    let contiguous = protected == start || *s.previous_relro && s.segment_address <= protected;
    let address = alignment.checked_align_up(start).ok_or(Failure::DoesNotFit)?;
    let end = address.checked_add(size).ok_or(Failure::DoesNotFit)?;
    let (offset, file_end) =
        if nobits { Some((*s.offset, *s.offset)) } else { file_range(&s, address, size) }.ok_or(Failure::DoesNotFit)?;
    // Only the first RELRO run counts: one a `--section-start` moved
    // elsewhere (`.got=0x600000`) would stretch the range over the gap
    // between, which no LOAD maps and the loader cannot protect. GNU ld
    // leaves such a run unprotected too.
    let extends = relro && (s.relro_start.is_none() || contiguous);
    s.section.addr = address;
    s.section.lma = Lma::new(address);
    s.section.offset = FileOffset::new(offset);
    if removed {
        return Ok(());
    }
    *s.address = end;
    *s.offset = file_end;
    *s.relro_start = if extends { Some(s.relro_start.unwrap_or(address)) } else { *s.relro_start };
    *s.relro_end = if extends { end } else { protected };
    *s.previous_relro = relro;
    *s.wrote_writable |= first_data;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Step, place_label};
    use bald_address_domains::{FileOffset, Lma};
    use bald_args_elf::Magic;
    use bald_arithmetic::Pow2Alignment;
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
    use bald_layout_merge_types::OutputSection;

    fn section(size: u64) -> OutputSection {
        OutputSection {
            mbind_node: 0,
            name: Box::default(),
            flags: SHF_ALLOC | SHF_WRITE,
            sh_type: SHT_PROGBITS,
            script_command: None,
            align: 8,
            size,
            entsize: 0,
            addr: 0,
            lma: Lma::new(0),
            offset: FileOffset::new(0),
            rank: 0,
            inputs: bald_output_section_bits::HostedInputs::ORDINARY,
            script_name_primary: false,
            backend_metadata: bald_output_section_bits::BackendMetadata::NONE,
            script_input_policy: bald_output_section_bits::ScriptInputPolicy::NONE,
        }
    }

    #[test]
    fn relro_run_moved_apart_does_not_stretch_the_range() {
        let (mut relro_start, mut relro_end) = (None, 0);
        let mut run = |sections: &mut [(OutputSection, bool)], at: u64| {
            let (mut address, mut offset) = (at, at & 0xfff);
            let (mut previous_relro, mut wrote_writable) = (false, false);
            for (section, relro) in sections {
                place_label(
                    Step {
                        section,
                        magic: Magic::Normal,
                        page: Pow2Alignment::new(0x1000).unwrap(),
                        relro: *relro,
                        segment_address: at,
                        segment_offset: at & 0xfff,
                        address: &mut address,
                        offset: &mut offset,
                        relro_start: &mut relro_start,
                        relro_end: &mut relro_end,
                        previous_relro: &mut previous_relro,
                        wrote_writable: &mut wrote_writable,
                        tbss_cursor: &mut None,
                    },
                    false,
                )
                .unwrap();
            }
        };
        // `.dynamic` in one segment, `--section-start=.got=0x600000` in another.
        run(&mut [(section(0x20), true)], 0x403000);
        run(&mut [(section(0x10), true), (section(0x8), false)], 0x600000);
        assert_eq!((relro_start, relro_end), (Some(0x403000), 0x403020));
        // One run still ends on the page the next section starts on.
        let (mut relro_start, mut relro_end) = (None, 0);
        let (mut address, mut offset) = (0x403000, 0);
        let (mut previous_relro, mut wrote_writable) = (false, false);
        for (size, relro) in [(0x20, true), (0x10, true), (0x8, false)] {
            place_label(
                Step {
                    section: &mut section(size),
                    magic: Magic::Normal,
                    page: Pow2Alignment::new(0x1000).unwrap(),
                    relro,
                    segment_address: 0x403000,
                    segment_offset: 0,
                    address: &mut address,
                    offset: &mut offset,
                    relro_start: &mut relro_start,
                    relro_end: &mut relro_end,
                    previous_relro: &mut previous_relro,
                    wrote_writable: &mut wrote_writable,
                    tbss_cursor: &mut None,
                },
                false,
            )
            .unwrap();
        }
        assert_eq!((relro_start, relro_end), (Some(0x403000), 0x404000));
    }

    #[test]
    fn tls_nobits_sections_follow_one_another() {
        let (mut address, mut offset, mut tbss_cursor) = (0x401000, 0x1000, None);
        let mut ends = Vec::new();
        for (flags, sh_type, align, size) in [
            (SHF_TLS, SHT_PROGBITS, 1, 8),
            (SHF_TLS, SHT_NOBITS, 16, 16),
            (SHF_TLS, SHT_NOBITS, 8, 24),
            (SHF_TLS, SHT_NOBITS, 1, 8),
            (0, SHT_PROGBITS, 8, 8),
        ] {
            let mut section = section(size);
            section.flags |= flags;
            section.sh_type = sh_type;
            section.align = align;
            place_label(
                Step {
                    section: &mut section,
                    magic: Magic::Normal,
                    page: Pow2Alignment::new(0x1000).unwrap(),
                    relro: false,
                    segment_address: 0x401000,
                    segment_offset: 0x1000,
                    address: &mut address,
                    offset: &mut offset,
                    relro_start: &mut None,
                    relro_end: &mut 0,
                    previous_relro: &mut false,
                    wrote_writable: &mut false,
                    tbss_cursor: &mut tbss_cursor,
                },
                false,
            )
            .unwrap();
            ends.push(section.addr);
        }
        // As lld: .tbssA +0x10, .tbssB +0x20, .tbssC +0x38; .data overlays them.
        assert_eq!(ends, [0x401000, 0x401010, 0x401020, 0x401038, 0x401008]);
        assert_eq!(tbss_cursor, Some(0x401040));
    }
    #[test]
    fn relative_insert_padding_remains_inside_the_mapped_relro_run() {
        let (mut address, mut offset) = (0x404000, 0x2000);
        let (mut start, mut end, mut previous) = (Some(0x403ff0), 0x403ff8, true);
        let mut table = section(8);
        place_label(
            Step {
                section: &mut table,
                magic: Magic::Normal,
                page: Pow2Alignment::new(0x1000).unwrap(),
                relro: true,
                segment_address: 0x403000,
                segment_offset: 0x1000,
                address: &mut address,
                offset: &mut offset,
                relro_start: &mut start,
                relro_end: &mut end,
                previous_relro: &mut previous,
                wrote_writable: &mut true,
                tbss_cursor: &mut None,
            },
            false,
        )
        .unwrap();
        assert_eq!((start, end), (Some(0x403ff0), 0x404008));
    }
}
