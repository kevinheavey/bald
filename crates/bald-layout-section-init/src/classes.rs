//! Section-class dummy headers retain their own surviving members' attributes.
use bald_elf_types::{SHF_COMPRESSED, SHF_EXCLUDE, SHF_GROUP, SHF_INFO_LINK, SHF_LINK_ORDER, SHF_MERGE};
use bald_input_types::{FileRef, InputSectionId};
use bald_script_claim::Claim;
use bald_script_class_state::{Class, Header};
use bald_script_sections::{InputSpec, InputSpecId, Sections};

fn add(class: &Class<InputSpec>, files: &[FileRef<'_>], section: InputSectionId, align: u64) {
    let input = &files[section.file().index()].sections[section.section().index()];
    class.add_header(Header {
        flags: input.sh_flags & !(SHF_COMPRESSED | SHF_EXCLUDE | SHF_GROUP | SHF_INFO_LINK | SHF_LINK_ORDER),
        sh_type: input.sh_type,
        align: align.max(1),
    });
}

/// Record what each class's members bring. Gives the name of a class that no
/// output section lists though an input, unclaimed before it, matches it: that
/// input would go nowhere. As in ld.lld, a class without members may be unused.
pub fn collect(
    script: &Sections,
    files: &[FileRef<'_>],
    inputs: impl Iterator<Item = (Option<InputSpecId>, InputSectionId, u64)>,
) -> Option<String> {
    let classes = script.classes.as_deref()?;
    let unused: Vec<_> = classes.iter().filter(|(_, class)| !class.used).collect();
    let mut stranded = None;
    let mut check = |claim: Option<InputSpecId>, section: InputSectionId| {
        let file = files[section.file().index()];
        let input = &file.sections[section.section().index()];
        let holds = |spec: &InputSpec| {
            claim.is_none_or(|claim| spec.rank < claim)
                && spec.matches(file.origin.source(file.name), file.section_name(input), input.sh_flags)
        };
        let class = unused.iter().find(|(_, class)| class.inputs.iter().any(holds));
        stranded = stranded.take().or_else(|| class.map(|(name, _)| name.to_string()));
    };
    let mut ranks = Vec::new();
    for class in classes.values() {
        class.clear_header();
        ranks.extend(class.inputs.iter().map(|input| (input.rank, class)));
    }
    ranks.sort_unstable_by_key(|&(rank, _)| rank);
    for (rank, section, align) in inputs {
        check(rank, section);
        let Some(rank) = rank else { continue };
        if let Ok(index) = ranks.binary_search_by_key(&rank, |&(rank, _)| rank) {
            add(ranks[index].1, files, section, align);
        }
    }
    // Merge fragments have their own layout stream rather than contributions.
    // Class membership still follows the same first matching script selector.
    for (file_index, file) in files.iter().enumerate() {
        for (section, input) in file.sections.iter().enumerate() {
            if input.sh_flags & (SHF_MERGE | SHF_EXCLUDE) != SHF_MERGE {
                continue;
            }
            let rank = match script.place(file.origin.source(file.name), file.section_name(input), input.sh_flags) {
                Some(bald_script_sections::Place::Into { rank, .. }) => Some(rank),
                Some(bald_script_sections::Place::Discard) => continue,
                None => None,
            };
            check(rank, InputSectionId::from_usize_unchecked(file_index, section));
            if let Some(rank) = rank
                && let Ok(index) = ranks.binary_search_by_key(&rank, |&(rank, _)| rank)
            {
                add(
                    ranks[index].1,
                    files,
                    InputSectionId::from_usize_unchecked(file_index, section),
                    input.sh_addralign,
                );
            }
        }
    }
    stranded
}

pub fn header(script: &Sections, output: &[u8]) -> Option<Header> {
    let mut result: Option<Header> = None;
    for class in
        script.classes.as_deref()?.values().filter(|class| class.outputs.iter().any(|name| name.as_bytes() == output))
    {
        if let Some(header) = class.header() {
            match result.as_mut() {
                Some(current) => current.merge(header),
                None => result = Some(header),
            }
        }
    }
    result
}
