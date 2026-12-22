//! Which output sections a script's description of another section takes in,
//! so that they get no place of their own.
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_script_claim::Claim;
use bald_script_sections::{Command, Place, Sections};

/// A description that lists a section class records its members' alignment as
/// linker-made sections do, but stays even while empty: members spill into it.
fn linker_made(sc: &Sections, output: &OutputSection) -> bool {
    output.backend_metadata.produced() && !sc.holds_class(output.inputs.boundary(), output.script_index())
}

/// Resolve explicit input ownership before implicit same-name hosting.
fn absorbed_into(
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    section: OutputSectionId,
) -> Option<OutputSectionId> {
    let o = &outsecs[section];
    if let Some(host) = o.combined_host() {
        return Some(host);
    }
    if (!sc.lld && o.script_index().is_some())
        || (sc.lld && !linker_made(sc, o))
        || fed.get(section.index()).copied().unwrap_or(false)
    {
        return None;
    }
    let named_host = |name: &[u8]| {
        outsecs
            .iter()
            .position(|x| x.name.as_ref() == name && x.script_index().is_some())
            .map(OutputSectionId::from_usize_unchecked)
    };
    // LLD's copy storage is a `.bss` input, placed where the script puts one.
    if sc.lld && o.name.as_ref() == b".dynbss" && sc.place(sc.linker_file(), &o.name, o.flags).is_none() {
        let placed = sc.place(sc.linker_file(), b".bss", o.flags);
        return named_host(if let Some(Place::Into { name, .. }) = placed { name } else { b".bss" });
    }
    let claim = sc.claim_linker_made(&o.name).or_else(|| {
        sc.place(sc.linker_file(), &o.name, o.flags).filter(|p| {
            sc.lld && sc.insert().is_none() || matches!(p, Place::Into { name, .. } if *name == o.name.as_ref())
        })
    });
    if !sc.lld
        && claim.is_none()
        && !sc.default_precedes
        && sc.insert().is_none()
        && o.backend_metadata.produced()
        && o.script_index().is_none()
        && let Some(host) = named_host(&o.name)
    {
        return Some(host);
    }
    if sc.lld && claim.is_none() && !sc.default_precedes {
        return named_host(&o.name);
    }
    match claim? {
        Place::Into { rank, .. } => {
            let command = sc.commands().iter().position(|c| matches!(c, Command::Output(o) if o.body.iter().any(|c| matches!(c, bald_script_sections::SecCommand::Input(i) if i.rank == rank))))?;
            outsecs.iter().position(|x| x.script_index() == Some(command)).map(OutputSectionId::from_usize_unchecked)
        }
        Place::Discard => None,
    }
}

/// Drop from `order` the linker-made sections that live inside a claimer.
pub fn drop_absorbed(sc: &Sections, outsecs: &[OutputSection], fed: &[bool], order: &mut Vec<OutputSectionId>) {
    order.retain(|s| {
        ((!sc.lld && outsecs[*s].script_index().is_some())
            || (sc.lld && !linker_made(sc, &outsecs[*s]))
            || !sc.lld
                && matches!(
                    outsecs[*s].sh_type,
                    bald_elf_types::SHT_REL | bald_elf_types::SHT_RELA | bald_elf_types::SHT_RELR
                )
            || sc.claim_linker_made(&outsecs[*s].name) != Some(Place::Discard))
            && absorbed_into(sc, outsecs, fed, *s).is_none_or(|host| host == *s)
    });
}
