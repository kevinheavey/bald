use bald_layout_merge_types::OutputSection;
use bald_layout_script_empty::EmptySections;
use bald_script_claim::Claim;

/// Empty backend inputs still contribute alignment and permissions; replay
/// skips their contents and does not create an otherwise empty output section.
/// GNU ld drops those no pattern takes, except `.got`, before they reach the
/// description of their name.
#[cold]
pub fn add_empty_inputs(
    made: &mut Vec<bald_layout_script_types::LinkerMade>,
    arch: bald_elf_types::Arch,
    outsecs: &[OutputSection],
    sc: &bald_script_sections::Sections,
) {
    let dynamic = outsecs.iter().any(|section| section.sh_type == bald_elf_types::SHT_DYNAMIC && section.size != 0);
    let plt: &[(&[u8], u64)] = if dynamic && arch.is_x86_family() { &[(b".plt", 16)] } else { &[] };
    for &(name, align) in EmptySections::made(arch).iter().chain(plt) {
        if dynamic && matches!(name, b".igot.plt" | b".iplt") {
            continue;
        }
        if made.iter().any(|input| input.name == name) {
            continue;
        }
        if let Some(&(_, flags)) = bald_script_linker_made::LINKER_MADE.iter().find(|&&(n, _)| n == name)
            && (sc.lld
                || name == b".got"
                || sc.claim_linker_made(name).is_some()
                || sc.place(sc.linker_file(), name, flags).is_some())
        {
            made.push(bald_layout_script_types::LinkerMade {
                name,
                id: None,
                sh_type: bald_elf_types::SHT_PROGBITS,
                size: 0,
                align,
                flags,
            });
        }
    }
}
