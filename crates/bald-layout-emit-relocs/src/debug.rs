use crate::ordered::Records;
use bald_elf_abi::Rela;
use bald_elf_types::{R_X86_64_32, R_X86_64_64, STT_SECTION};
use bald_input_types::ObjectFile;
use bald_layout_merge_types::{FragMap, PreparedFragments};
use bald_layout_placement::{DROPPED, MERGE_SEC, Placement};

/// Absolute references to local section symbols dominate large x86-64
/// debug tables. Only use this for non-allocated sections with no offset
/// remapping, including remapping in referenced sections.
pub struct SectionReferences<'a, 'link> {
    pub obj: &'a ObjectFile<'link>,
    pub placements: &'a [Placement],
    pub section_sym: &'a [u32],
    pub merge: &'a [FragMap<'link>],
    pub base: u64,
}

enum Target<'link> {
    Dropped,
    Plain(u32, i64),
    Merged(u32, i64, PreparedFragments<'link>),
}

impl<'link> SectionReferences<'_, 'link> {
    #[inline]
    fn local(&self, index: usize) -> Option<Target<'link>> {
        let obj = self.obj;
        if index == 0 || index >= obj.first_global {
            return None;
        }
        let local = obj.symbols.get(index)?;
        if local.sym_type() != STT_SECTION {
            return None;
        }
        let p = self.placements.get(obj.sym_real_section(index)?.index())?;
        let value = local.st_value as i64;
        if p.out_sec == MERGE_SEC {
            let map = &self.merge[p.merge_map().index()];
            Some(Target::Merged(self.section_sym[map.outsec.index()], value, map.prepare_lookup()))
        } else if p.out_sec == DROPPED {
            Some(Target::Dropped)
        } else {
            let target = p.out_sec.output_section()?;
            Some(Target::Plain(self.section_sym[target.index()], (p.offset as i64).wrapping_add(value)))
        }
    }

    /// Return the first record needing the full path, or None after
    /// consuming the entire run. The caller retains its original index.
    #[inline(never)]
    pub fn write_until_other(
        &self,
        records: &mut impl Iterator<Item = (usize, Rela)>,
        output: &mut Records<'_>,
    ) -> Option<(usize, Rela)> {
        // Zero always takes the general path. A nonzero hit therefore
        // belongs to the last section symbol we successfully classified.
        let mut last = 0;
        let mut target = Target::Dropped;
        for (i, rela) in records {
            let sym = rela.sym();
            if sym == 0 || !matches!(rela.rtype(), R_X86_64_32 | R_X86_64_64) {
                return Some((i, rela));
            }
            if last != sym {
                let Some(next) = self.local(sym as usize) else { return Some((i, rela)) };
                target = next;
                last = sym;
            }
            let (r_info, r_addend) = match target {
                // Keep the site and emit R_X86_64_NONE for dead targets.
                Target::Dropped => (0, 0),
                Target::Plain(section, offset) => {
                    (u64::from(section) << 32 | u64::from(rela.rtype()), offset.wrapping_add(rela.r_addend))
                }
                Target::Merged(section, value, lookup) => {
                    // A section symbol consumes its addend in the fragment
                    // lookup. The retained addend is relative to the output
                    // section, so we can use the mapped offset directly.
                    let at = value.wrapping_add(rela.r_addend).max(0) as u64;
                    let Ok(offset) = lookup.map_offset(at) else {
                        return Some((i, rela));
                    };
                    (u64::from(section) << 32 | u64::from(rela.rtype()), offset as i64)
                }
            };
            output.push(Rela { r_offset: self.base + rela.r_offset, r_info, r_addend });
        }
        None
    }
}
