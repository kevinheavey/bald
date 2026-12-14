impl SectionBoundary {
    #[inline(always)]
    fn bind(
        name: NameId,
        segment: &str,
        section: &str,
        end: bool,
        out_secs: &mut Vec<OutSec>,
        routing: &bald_macho_section_renames::Routing<'_>,
    ) -> Self {
        // Output sections already carry their routed names: `__DATA,__const`
        // is `__DATA_CONST,__const`, and a `-rename_section` source is its
        // destination. The bound names the section its inputs went to, as
        // ld64.lld resolves it; matching the raw name would add an empty
        // section beside the real one and resolve to that.
        let (segment, section) =
            if routing.active() { routing.input(segment, section) } else { routing.unrouted(segment, section) };
        let index =
            out_secs.iter().position(|out| out.segname == segment && out.sectname == section).unwrap_or_else(|| {
                let kind = match section {
                    "__common" | "__bss" => S_ZEROFILL,
                    "__thread_bss" => S_THREAD_LOCAL_ZEROFILL,
                    _ => S_REGULAR,
                };
                let mut output = output_section(segment, section, kind, 0, 0);
                output.zerofill = matches!(kind, S_ZEROFILL | S_THREAD_LOCAL_ZEROFILL);
                out_secs.push(output);
                out_secs.len() - 1
            });
        Self { name, section: OutputSectionId::from_usize_unchecked(index), end }
    }

    #[inline(always)]
    fn address(self, out_secs: &[OutSec]) -> u64 {
        let section = &out_secs[self.section.index()];
        section.addr + if self.end { section.extent.allocated() } else { 0 }
    }
}
