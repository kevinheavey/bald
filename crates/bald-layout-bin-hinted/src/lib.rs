//! A cache of the output sections that ordinary LLD output names bind to.
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;
use bald_section_hints::{HintedName, NAMES};

/// Ordinary LLD output names have one primary binding throughout the fold.
pub struct HintedSections([Option<OutputSectionId>; NAMES.len()]);

impl HintedSections {
    pub fn new() -> Self {
        Self([None; NAMES.len()])
    }

    #[inline]
    fn hit(&self, out: &OutSecs, name: HintedName, sh_type: u32) -> Option<OutputSectionId> {
        self.0[name.index()].filter(|&id| out.secs[id].sh_type == sh_type)
    }

    #[inline]
    pub fn section(&mut self, out: &mut OutSecs, name: HintedName, flags: u64, sh_type: u32) -> OutputSectionId {
        if let Some(id) = self.hit(out, name, sh_type) {
            return id;
        }
        // Looking up a different ELF type can change the output header.
        let id = out.get_sec_for(name.bytes(), flags, sh_type, true);
        self.0[name.index()] = Some(id);
        id
    }
}

impl Default for HintedSections {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::HintedSections;
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHT_INIT_ARRAY, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS};
    use bald_layout_script_types::OutSecs;
    use bald_section_hints::{HintedName, NAMES};

    #[test]
    fn interleaved_hints_follow_the_ordinary_name_binding_and_header_type() {
        for initial_names in [0, 260] {
            let mut actual = OutSecs::default();
            let mut expected = OutSecs::default();
            let mut cache = HintedSections::new();
            for i in 0..initial_names {
                let name = format!(".custom.{i}");
                actual.get_sec_for(name.as_bytes(), 0, SHT_PROGBITS, true);
                expected.get_sec_for(name.as_bytes(), 0, SHT_PROGBITS, true);
            }
            for ty in [SHT_INIT_ARRAY, SHT_INIT_ARRAY, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS] {
                for (index, bytes) in NAMES.iter().enumerate().rev() {
                    let name = HintedName::from_output(bytes).unwrap();
                    let flags = if index % 2 == 0 { SHF_ALLOC | SHF_TLS } else { 0 };
                    let id = cache.section(&mut actual, name, flags, ty);
                    let reference = expected.get_sec_for(bytes, flags, ty, true);
                    assert_eq!(id, reference);
                    assert_eq!(actual.secs[id].name, expected.secs[reference].name);
                    assert_eq!(actual.secs[id].sh_type, expected.secs[reference].sh_type);
                    assert_eq!(actual.secs[id].flags, expected.secs[reference].flags);
                    // An unhinted input can change the same header between hits.
                    actual.get_sec_for(bytes, flags, SHT_NOBITS, true);
                    expected.get_sec_for(bytes, flags, SHT_NOBITS, true);
                }
            }
            assert_eq!(actual.secs.len(), expected.secs.len());
        }
    }
}

#[cfg(all(kani, test))]
mod proof;
