use bald_address_domains::{FileOffset, Lma};
use bald_args_elf::Magic;
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{SHF_TLS, SHF_WRITE};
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

#[cfg(kani)]
mod proofs;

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
#[inline]
pub fn place(mut s: Step<'_>) -> Option<()> {
    place_inner(&mut s)
}

/// A removed GNU output still supplies an aligned address to its input labels.
#[inline]
pub fn place_label(mut s: Step<'_>, removed: bool) -> Option<()> {
    if !removed {
        return place(s);
    }
    let (address, offset) = (*s.address, *s.offset);
    let relro = (*s.relro_start, *s.relro_end, *s.previous_relro);
    let (wrote, tbss) = (*s.wrote_writable, *s.tbss_cursor);
    place_inner(&mut s)?;
    (*s.address, *s.offset) = (address, offset);
    (*s.relro_start, *s.relro_end, *s.previous_relro) = relro;
    (*s.wrote_writable, *s.tbss_cursor) = (wrote, tbss);
    Some(())
}

fn place_inner(s: &mut Step<'_>) -> Option<()> {
    let alignment = Pow2Alignment::new(s.section.align)?;
    let tbss = s.section.flags & SHF_TLS != 0 && s.section.is_nobits();
    let data_gap =
        if s.magic == Magic::NMagic && !*s.wrote_writable && s.section.flags & SHF_WRITE != 0 && s.section.size != 0 {
            if s.page.offset(*s.address) == 0 { 0 } else { s.page.get() }
        } else {
            0
        };
    if !tbss
        && s.magic == Magic::NMagic
        && !*s.wrote_writable
        && s.section.flags & SHF_WRITE != 0
        && s.section.size != 0
    {
        *s.wrote_writable = true;
        // GNU's unpaged data transition keeps dot's within-page offset.
        if !s.section.is_nobits() {
            *s.offset = s.offset.checked_add(data_gap)?;
        }
        *s.address = s.address.checked_add(data_gap)?;
    }
    if tbss {
        s.section.addr = alignment.checked_align_up(s.tbss_cursor.unwrap_or(s.address.checked_add(data_gap)?))?;
        *s.tbss_cursor = Some(s.section.addr.checked_add(s.section.size)?);
        s.section.lma = Lma::at_vma(s.section.addr);
        s.section.offset = FileOffset::new(*s.offset);
    } else {
        let this_relro = s.relro && (s.section.size > 0 || *s.previous_relro);
        if *s.previous_relro && !this_relro {
            let aligned = s.page.checked_align_up(*s.address)?;
            if !s.section.is_nobits() {
                *s.offset = s.offset.checked_add(aligned - *s.address)?;
            }
            if *s.relro_end == *s.address {
                *s.relro_end = aligned;
            }
            *s.address = aligned;
        }
        // A relative INSERT alignment can leave mapped padding inside the
        // same uninterrupted RELRO run. A separately placed LOAD resets the
        // run and still must not extend RELRO across an unmapped gap.
        let contiguous = *s.relro_end == *s.address || *s.previous_relro && s.segment_address <= *s.relro_end;
        *s.previous_relro = this_relro;
        let pad = alignment.checked_align_up(*s.address)? - *s.address;
        *s.address = s.address.checked_add(pad)?;
        s.section.addr = *s.address;
        s.section.lma = Lma::new(*s.address);
        if s.section.is_nobits() {
            s.section.offset = FileOffset::new(*s.offset);
        } else {
            *s.offset = s
                .offset
                .checked_add(pad)?
                .max(s.segment_offset.checked_add(s.address.checked_sub(s.segment_address)?)?);
            s.section.offset = FileOffset::new(*s.offset);
            *s.offset = s.offset.checked_add(s.section.size)?;
        }
        *s.address = s.address.checked_add(s.section.size)?;
        // Only the first RELRO run counts: one a `--section-start` moved
        // elsewhere (`.got=0x600000`) would stretch the range over the gap
        // between, which no LOAD maps and the loader cannot protect. GNU ld
        // leaves such a run unprotected too.
        if this_relro && (s.relro_start.is_none() || contiguous) {
            s.relro_start.get_or_insert(s.section.addr);
            *s.relro_end = *s.address;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::{Step, place};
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
                place(Step {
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
                })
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
            place(Step {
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
            })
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
            place(Step {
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
            })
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
        place(Step {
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
        })
        .unwrap();
        assert_eq!((start, end), (Some(0x403ff0), 0x404008));
    }
}
