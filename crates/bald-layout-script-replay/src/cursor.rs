//! Which outputs move the location counter for the sections after them.
use bald_elf_types::SHF_ALLOC;
use bald_layout_merge_types::OutputSection;

/// Whether BFD's default region moves past `output`: allocated, or loaded as
/// an INFO-like type, and not ignored.
pub fn moves_default_region(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    (id, output): (usize, &OutputSection),
    description: Option<&bald_script_sections::OutputSection>,
) -> bool {
    output.flags & SHF_ALLOC != 0
        && (output.size != 0 || output.inputs.any() && !inputs.ignored((id, output), description))
        // BFD keeps SEC_LOAD on an INFO-like section only from allocated inputs.
        || output.allocated_script_inputs() && description.is_some_and(|d| d.nonalloc)
}
