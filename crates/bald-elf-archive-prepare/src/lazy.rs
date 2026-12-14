{
    /// A relocatable ELF object's `(e_machine, ELFCLASS32, big-endian)`. LLD
    /// skips other members (a shared object, say) with a warning.
    fn elf_ident(data: &[u8]) -> Option<(u16, bool, bool)> {
        let (elf32, big_endian) = (data.get(4) == Some(&1), data.get(5) == Some(&2));
        let half = |at: usize| {
            let bytes = <[u8; 2]>::try_from(data.get(at..at + 2)?).ok()?;
            Some(if big_endian { u16::from_be_bytes(bytes) } else { u16::from_le_bytes(bytes) })
        };
        let relocatable = data.starts_with(b"\x7fELF") && half(16)? == 1;
        relocatable.then_some((half(18)?, elf32, big_endian))
    }

    // LLD infers the target from lazy archive members too: `ld.lld lib.a`
    // links, with nothing extracted. Stop at the first input that names one.
    options.roots.ld_lld.then(|| {
        units.iter().find_map(|unit| match unit.extraction_view() {
            ExtractionView::Summary { data, lazy: true, .. } => Some(elf_ident(data)),
            ExtractionView::Object(object) if object.e_machine == 0 => None,
            ExtractionView::Summary { .. } => None,
            ExtractionView::Object(_) | ExtractionView::Dso(_) => Some(None),
        })
    })
}
