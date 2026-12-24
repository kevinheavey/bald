use bald_macho_input::MachoObject;
use bald_macho_section_name::SectionName;

/// Name the sections of changed objects after the output sections that a full
/// link puts them in.
pub fn name(objects: &mut [MachoObject<'_>], (separate_literals, data_const): (bool, bool)) {
    for section in objects.iter_mut().flat_map(|object| object.sections.iter_mut()) {
        let merged = section.sect_type() == bald_macho_types::S_CSTRING_LITERALS
            && !separate_literals
            && section.sectname != "__objc_methname";
        if merged {
            section.segname = SectionName::literal("__TEXT");
            section.sectname = SectionName::literal("__cstring");
        } else if section.segname == "__TEXT" && section.sectname == "__StaticInit" {
            section.sectname = SectionName::literal("__text");
        } else if data_const
            && section.segname == "__DATA"
            && bald_macho_section_renames::const_data(Some(true), true, &section.segname, &section.sectname)
        {
            section.segname = SectionName::literal("__DATA_CONST");
        }
    }
}
