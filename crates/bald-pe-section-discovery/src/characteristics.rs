use bald_coff_types::{
    IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ,
    IMAGE_SCN_MEM_WRITE, OUTPUT_CHARACTERISTICS_MASK,
};

use bald_pe_section_plan::attributes::standard_characteristics as standard;

pub(super) fn input(name: &[u8], chars: u32) -> u32 {
    match name {
        // LLD fixes GNU import, export, resource and CRT partial sections
        // before binning them into output headers.
        b".idata" | b".edata" | b".rsrc" | b".CRT" => IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        // The template of thread-local data and the lists of constructors each
        // have to be one range, whatever attributes their parts have. LLD makes
        // several sections of them and so loses variables and constructors.
        b".tls" | b".ctors" | b".dtors" if chars & (IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_DISCARDABLE) == 0 => {
            IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE
        }
        _ => chars & OUTPUT_CHARACTERISTICS_MASK,
    }
}

/// Standard merge targets exist with LLD's permissions even without an input
/// contribution; an arbitrary new name inherits the first source's flags.
pub(super) fn merge_destinations<'a>(
    objects: &'a [bald_coff::CoffObject<'a>],
    sections: &mut Vec<bald_pe_write_plan::OutSec>,
    names: &mut rustc_hash::FxHashMap<&'a [u8], bald_pe_write_types::OutputSectionId>,
) {
    for object in objects {
        for argument in object.directive_values(bald_coff_directive_option::DirectiveOption::Merge) {
            let Some(at) = argument.iter().position(|&b| b == b'=') else {
                continue;
            };
            let name = &argument[at + 1..];
            if names.contains_key(name) {
                continue;
            }
            let Some(chars) = standard(name) else {
                continue;
            };
            let id = bald_pe_write_types::OutputSectionId::from_usize_unchecked(sections.len());
            let mut section = crate::output_section(name);
            section.chars = chars;
            sections.push(section);
            names.insert(name, id);
        }
    }
}
