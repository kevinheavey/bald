use anyhow::Result;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;
use bald_layout_script_state::PassInputs;
use bald_script_claim::Claim;
use bald_script_sections::Sections;

pub fn validate(outsecs: &[OutputSection], placements: &[&mut [Placement]], inputs: &PassInputs<'_>) -> Result<()> {
    if !inputs.layout.page.is_power_of_two() {
        return Err(bald_error::internal(format!(
            "internal error: script layout page size {} is not a power of two",
            inputs.layout.page
        )));
    }
    if !inputs.anchors.is_empty() && inputs.anchors.len() != outsecs.len() {
        return Err(bald_error::internal(format!(
            "internal error: script layout has {} output sections but {} anchors",
            outsecs.len(),
            inputs.anchors.len()
        )));
    }
    let command_count = inputs.layout.sections.commands().len();
    for (section, &anchor) in inputs.anchors.iter().enumerate() {
        if anchor < -1 || usize::try_from(anchor).is_ok_and(|anchor| anchor >= command_count) {
            return Err(bald_error::internal(format!(
                "internal error: script anchor for output section {section} names command {anchor}, but only {command_count} exist"
            )));
        }
    }
    // Order and replay ownership are independent facts of the same output ID.
    // One indexed byte records both without hashing each plan on every pass.
    let mut seen = vec![0u8; outsecs.len()];
    for output in inputs.layout.order {
        let section = output.index();
        let slot = seen.get_mut(section).ok_or_else(|| {
            bald_error::internal(format!("internal error: script order names missing output section {section}"))
        })?;
        if *slot & 1 != 0 {
            return Err(bald_error::internal(format!(
                "internal error: output section {section} occurs twice in script order"
            )));
        }
        *slot |= 1;
    }
    for plan in inputs.plans {
        let output = plan.out_sec.index();
        if output >= outsecs.len() {
            return Err(bald_error::internal(format!(
                "internal error: script plan names missing output section {output}"
            )));
        }
        if seen[output] & 2 != 0 {
            return Err(bald_error::internal(format!(
                "internal error: output section {output} has multiple script replay plans"
            )));
        }
        seen[output] |= 2;
        for item in &plan.items {
            let bald_layout_script_types::ScriptItem::Input { section, .. } = item else {
                continue;
            };
            let file = section.file().index();
            let section_index = section.section().index();
            if placements.get(file).is_none_or(|file| section_index >= file.len()) {
                return Err(bald_error::internal(format!(
                    "internal error: script plan names missing input section {file}:{section_index}"
                )));
            }
        }
    }
    for dot in inputs.layout.script_dots {
        let section = dot.section.index();
        if section >= outsecs.len() {
            return Err(bald_error::internal(format!(
                "internal error: script symbol site names missing output section {section}"
            )));
        }
    }
    Ok(())
}

/// GNU ld cannot write the linker's dynamic tables, GOT or PLT into a
/// NOLOAD output, under their own name or another. Its notes, unwind tables
/// and COPY storage may go there.
pub fn noload_tables(
    plan: &bald_layout_script_types::ScriptSecPlan,
    host: &OutputSection,
    made: &[bald_layout_script_types::LinkerMade],
    lld: bool,
) -> Result<()> {
    if lld || !plan.noload() {
        return Ok(());
    }
    let hosted = |name: &[u8]| {
        plan.items
            .iter()
            .any(|item| matches!(item, bald_layout_script_types::ScriptItem::Synthetic { name: n } if *n == name))
    };
    for input in made.iter().filter(|m| m.size != 0 && m.flags & bald_elf_types::SHF_ALLOC != 0) {
        let kept = input.name.starts_with(b".note.")
            || input.name.starts_with(b".eh_frame")
            || matches!(input.name, b".dynbss" | b".data.rel.ro");
        if !kept && (input.id == Some(plan.out_sec) || hosted(input.name)) {
            anyhow::bail!("section {} has no contents (NOLOAD)", String::from_utf8_lossy(&host.name));
        }
    }
    Ok(())
}
/// Synthetic inputs obey the same TLS and file-content contracts as objects.
pub fn backend(
    plan: &bald_layout_script_types::ScriptSecPlan,
    host: &OutputSection,
    made: &[bald_layout_script_types::LinkerMade],
    lld: bool,
) -> Result<()> {
    for item in &plan.items {
        if let bald_layout_script_types::ScriptItem::Synthetic { name } = item
            && let Some(input) = made.iter().find(|m| m.name == *name && m.size != 0)
        {
            if host.inputs.any() && (host.flags ^ input.flags) & bald_elf_types::SHF_TLS != 0 {
                anyhow::bail!(
                    "incompatible section flags for {}: <internal>:({})",
                    String::from_utf8_lossy(&host.name),
                    String::from_utf8_lossy(name)
                );
            }
            // As LLD, any type may follow inputs without file contents.
            let kind = host.script_input_type().unwrap_or(host.sh_type);
            if lld
                && host.inputs.any()
                && kind != bald_elf_types::SHT_NOBITS
                && !bald_elf_section_contracts::types_compatible(kind, input.sh_type)
            {
                anyhow::bail!(
                    "section type mismatch for {}: <internal>:({})",
                    String::from_utf8_lossy(&host.name),
                    String::from_utf8_lossy(name)
                );
            }
        }
    }
    Ok(())
}

/// GNU ld refuses a script that discards a table the dynamic output needs.
pub fn check_discarded_plt(sc: &Sections, outsecs: &[OutputSection]) -> Result<()> {
    let dynstr = !sc.lld && sc.claim_linker_made(b".dynstr") != Some(bald_script_sections::Place::Discard);
    let required_table = |section: &&OutputSection| {
        !sc.lld
            && section.backend_metadata.produced()
            && (dynstr && matches!(section.name.as_ref(), b".dynsym" | b".hash" | b".gnu.hash")
                || matches!(section.name.as_ref(), b".gnu.version" | b".gnu.version_d" | b".gnu.version_r"))
    };
    let discarded = |o: &&OutputSection| {
        (required_table(o)
            || o.size > 0
                && (matches!(o.name.as_ref(), b".plt" | b".iplt" | b".glink" | b".text.iplt")
                    || !sc.lld && o.name.as_ref() == b".got.plt"
                    // IFUNC slots, the IBT PLT and COPY storage the image still needs.
                    || o.backend_metadata.produced()
                        && matches!(o.name.as_ref(), b".igot" | b".igot.plt" | b".plt.sec" | b".dynbss" | b".data.rel.ro")))
            && sc.claim_linker_made(&o.name) == Some(bald_script_sections::Place::Discard)
    };
    match outsecs.iter().find(discarded) {
        Some(section) if required_table(&section) => Err(bald_error::invalid_invocation(format!(
            "could not find section {}",
            String::from_utf8_lossy(&section.name)
        ))),
        Some(o) => Err(bald_error::invalid_invocation(format!(
            "discarded output section: `{}'",
            String::from_utf8_lossy(&o.name)
        ))),
        None => Ok(()),
    }
}
