//! The check that output sections share no addresses, and when its failure
//! must wait for relaxation.
use anyhow::Result;
use bald_elf_types::Arch;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_segments::validate_section_addresses;
use bald_script_sections::Sections;

/// Check that no output sections share addresses. Gives the failure instead
/// where relaxation may still part them; `noinhibit` only warns.
pub fn check_sections(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    (check, arch): (bool, Arch),
    kind: (bool, bool, bool),
    script: Option<&Sections>,
) -> Result<Option<String>> {
    let noinhibit = script.is_some_and(|script| script.noinhibit_exec);
    if !check || !noinhibit && !arch.relaxes_code() {
        validate_section_addresses(outsecs, order, check, arch, kind, script)?;
        return Ok(None);
    }
    validate_section_addresses(outsecs, order, false, arch, kind, script)?;
    match validate_section_addresses(outsecs, order, true, arch, kind, script) {
        Err(error) if arch.relaxes_code() => return Ok(Some(error.to_string())),
        Err(error) => diagnostics.warn(format_args!("{error}")),
        Ok(()) => {}
    }
    Ok(None)
}
