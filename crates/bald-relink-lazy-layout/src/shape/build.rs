/// Derive only on edits. Preserve all applied relocation windows and copy raw
/// gaps; changed relocation records or explicit addends cannot match the hash.
pub fn build(data: &[u8], jobs: &[SectionCopyRecord]) -> Option<Shape> {
    let ranges = placed_data(data, jobs)?;
    let hash = hash_ranges(data, &ranges);
    let view = Elf64View::parse(data).ok()?;
    let mut copies = Vec::new();
    for (bytes, job) in ranges {
        let mut windows = Vec::new();
        let mut preserve = |offset: u64, kind: u32| {
            if kind != 0 {
                windows.push(PreservedField::checked(offset, kind, bytes.len())?);
            }
            Some(())
        };
        for reloc in view.sections().filter(|s| s.info() as usize == job.section.index()) {
            match reloc.section_type() {
                SHT_REL => return None,
                SHT_RELA => {
                    let entries = data.get(reloc.file_range(data.len())?)?;
                    if entries.len() % 24 != 0 {
                        return None;
                    }
                    for entry in entries.as_chunks::<24>().0 {
                        preserve(read_u64_le(entry, 0)?, read_u32_le(entry, 8)?)?;
                    }
                }
                SHT_CREL => {
                    let entries = data.get(reloc.file_range(data.len())?)?;
                    let explicit = bald_elf_crel::CrelTable::parse(entries).ok()?.explicit()?;
                    for entry in explicit.decode().ok()? {
                        preserve(entry.r_offset, entry.rtype())?;
                    }
                }
                _ => {}
            }
        }
        windows.sort_unstable_by_key(|r| r.0.start);
        let mut at = 0;
        for w in windows.into_iter().map(|field| field.0).chain(std::iter::once(bytes.len()..bytes.len())) {
            if w.start > at {
                copies.push(Copy {
                    source: bytes.start.checked_add(at)?..bytes.start.checked_add(w.start)?,
                    output: job.output_offset.checked_add(at as u64)?,
                });
            }
            at = at.max(w.end);
        }
    }
    Some(Shape { hash, copies })
}
