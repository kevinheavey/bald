//! ELF section header numbering: where each output section's header goes
//! after the null header, the symbol and string tables' indices, and the
//! headers that relocation and link-order sections point at.
use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_layout_merge_types::{LinkOrderTarget, OutputSectionId};
use bald_layout_types::OutputRelocationSection;

#[derive(Clone, Copy)]
pub struct SectionNumbering {
    output_count: usize,
    pub symtab: u32,
    pub strtab: u32,
}

#[derive(Clone, Copy, Default)]
pub struct SectionLinks {
    pub relocation_target: Option<u32>,
    pub order_target: Option<u32>,
}

/// Resolve section relationships once instead of searching the output order
/// and link-order list for every header. Ordinary links allocate nothing.
/// The caller has already validated every section in `order`.
// Keep this optional indexing pass out of write_tail: inlining it slowed
// ordinary small links even when neither kind of relationship was present.
#[cold]
#[inline(never)]
pub fn index_section_links(
    output_count: usize,
    order: &[OutputSectionId],
    numbering: SectionNumbering,
    relocations: &[OutputRelocationSection],
    ordered: &[LinkOrderTarget],
) -> Vec<SectionLinks> {
    if relocations.len() + ordered.len() == 0 {
        return Vec::new();
    }
    let mut indices = vec![0u32; output_count];
    for (position, section) in order.iter().enumerate() {
        // The first header wins if an ID occurs more than once.
        if indices[section.index()] == 0 {
            indices[section.index()] = numbering.output(position);
        }
    }
    let index_of = |section: OutputSectionId| indices.get(section.index()).copied().unwrap_or(0);
    let mut links = vec![SectionLinks::default(); output_count];
    for relocation in relocations {
        if let Some(link) = links.get_mut(relocation.section.index()) {
            // The last relocation record for a section wins.
            link.relocation_target = Some(index_of(relocation.target));
        }
    }
    for target in ordered {
        if let Some(link) = links.get_mut(target.section.index()) {
            // The first link-order record wins.
            if link.order_target.is_none() {
                link.order_target = Some(index_of(target.target));
            }
        }
    }
    links
}

impl SectionNumbering {
    pub fn new(output_count: usize) -> Result<Self> {
        // The four mandatory headers, and room for `.symtab_shndx`.
        let section_count = output_count.checked_add(5).context("ELF section count overflows usize")?;
        let section_count =
            u32::try_from(section_count).map_err(|e| int_context(e, "ELF section count exceeds u32"))?;
        Ok(Self { output_count, symtab: section_count - 4, strtab: section_count - 3 })
    }

    #[inline]
    pub fn output(self, index: usize) -> u32 {
        debug_assert!(index < self.output_count);
        // `new` proved that output_count + the four mandatory section
        // headers fits u32, so every preceding output index does too.
        index as u32 + 1
    }
}

#[cfg(test)]
mod tests;
