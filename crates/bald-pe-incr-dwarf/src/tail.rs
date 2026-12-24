//! Where the image's debug sections lie. They are its last, and no loaded
//! byte says where one is, so a patch may move them all: each keeps its
//! exact size, the next starts on the page after it, and one that outgrows
//! its place in the file goes to the end, with a hole behind it to grow in.
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::OutputState;
use bald_pe_incr_tables::headers::Headers;

/// The debug sections' (output, header), by address.
pub struct Tail(Vec<(usize, usize)>);

/// What a patch makes of an output: its size and where its file bytes go.
struct Grown {
    header: usize,
    size: u64,
    raw: u64,
    at: u64,
}

fn end(headers: &Headers) -> u64 {
    headers.sections.iter().map(|s| u64::from(s.raw_offset) + u64::from(s.raw_size)).max().unwrap_or(0)
}

impl Tail {
    pub fn find(outputs: &[OutputState], headers: &Headers) -> Result<Self, String> {
        let mut tail = Vec::new();
        for (index, out) in outputs.iter().enumerate().filter(|(_, out)| out.rva != 0) {
            if !bald_coff_types::section_family::is_dwarf(&out.name) {
                continue;
            }
            let (number, header) = headers.section_at(out.rva).ok_or("a debug section has no header")?;
            if u64::from(header.virtual_size) != out.size || u64::from(header.raw_offset) != out.file_off {
                return Err("a debug section's header does not describe it".into());
            }
            tail.push((index, number));
        }
        tail.sort_unstable_by_key(|&(_, number)| headers.sections[number].rva);
        let first = tail.first().map_or(u32::MAX, |&(_, number)| headers.sections[number].rva);
        if (headers.sections.iter().enumerate())
            .any(|(number, s)| s.rva >= first && !tail.iter().any(|&(_, debug)| debug == number))
        {
            return Err("a section follows the debug information, which cannot grow".into());
        }
        if headers.section_alignment < 0x1000 {
            return Err("debug information cannot move in a directly mapped image".into());
        }
        Ok(Self(tail))
    }

    /// Give each output its size of `sizes`, and the image headers that say so.
    pub fn lay_out(
        &self,
        outputs: &mut [OutputState],
        sizes: &[u64],
        headers: &Headers,
        image: &mut Image<'_>,
    ) -> Result<(), String> {
        const LIMIT: &str = "the image's debug information exceeds PE limits";
        let word = |n: u64| u32::try_from(n).map_err(|_| LIMIT);
        let alignment = u64::from(headers.file_alignment.max(1));
        let mut end = end(headers).next_multiple_of(alignment);
        let mut grown = Vec::new();
        // The last in the file first: it grows where it is, and those that
        // move go behind it.
        let mut changed: Vec<_> = self.0.iter().filter(|&&(index, _)| sizes[index] != outputs[index].size).collect();
        changed.sort_unstable_by_key(|&&(_, number)| std::cmp::Reverse(headers.sections[number].raw_offset));
        for &(index, number) in changed {
            let header = &headers.sections[number];
            let raw = sizes[index].next_multiple_of(alignment);
            // Only the symbol table follows the last section, and is written anew.
            let room = (headers.sections.iter())
                .filter(|s| s.raw_size != 0 && s.raw_offset > header.raw_offset)
                .map(|s| u64::from(s.raw_offset - header.raw_offset))
                .min();
            let at = if room.is_none_or(|room| raw <= room) { u64::from(header.raw_offset) } else { end };
            end = end.max((at + raw + raw / 2 + (16 << 10)).next_multiple_of(alignment));
            grown.push(Grown { header: number, size: sizes[index], raw, at });
        }
        word(end)?;
        for grown in &grown {
            let header = &headers.sections[grown.header];
            if grown.at == u64::from(header.raw_offset) {
                continue;
            }
            let moved = image
                .read(header.raw_offset as usize, header.virtual_size as usize)
                .ok_or("a debug section is outside the file")?
                .into_owned();
            if image.len() < (grown.at + grown.raw) as usize {
                image.resize((grown.at + grown.raw) as usize);
            }
            image.write(grown.at as usize, &moved)?;
        }
        for grown in &grown {
            let header = &headers.sections[grown.header];
            let stop = (grown.at + grown.raw) as usize;
            if image.len() < stop {
                image.resize(stop);
            }
            let from = grown.at as usize + header.virtual_size as usize;
            image.fill(from, stop - from, 0)?;
            image.write(header.at + 8, &word(grown.size)?.to_le_bytes())?;
            image.write(header.at + 16, &word(grown.raw)?.to_le_bytes())?;
            image.write(header.at + 20, &word(grown.at)?.to_le_bytes())?;
        }
        let (Some(&(_, first)), page) = (self.0.first(), u64::from(headers.section_alignment)) else { return Ok(()) };
        let mut rva = u64::from(headers.sections[first].rva);
        for &(index, number) in &self.0 {
            let output = &mut outputs[index];
            if let Some(grown) = grown.iter().find(|grown| grown.header == number) {
                (output.size, output.raw, output.file_off) = (grown.size, grown.size, grown.at);
            }
            if output.rva != rva {
                output.rva = rva;
                image.write(headers.sections[number].at + 12, &word(rva)?.to_le_bytes())?;
            }
            rva = (rva + output.size.max(1)).next_multiple_of(page);
        }
        image.write(headers.size_of_image_at(), &word(rva)?.to_le_bytes())?;
        // GNU ld leaves debug sections out of SizeOfInitializedData.
        if !crate::gnu(headers, image) {
            let more: u64 = grown.iter().map(|g| g.raw - u64::from(headers.sections[g.header].raw_size)).sum();
            let at = headers.optional + 8;
            let before = image.read_u32(at).ok_or("the size of the initialized data is unreadable")?;
            image.write(at, &word(u64::from(before) + more)?.to_le_bytes())?;
        }
        Ok(())
    }
}
