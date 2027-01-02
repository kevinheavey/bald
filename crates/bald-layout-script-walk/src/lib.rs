mod walker;
use bald_layout_placement::Placements;
use bald_layout_script_state::{PassInputs, PassResult};
pub fn one_pass(
    outsecs: &mut [bald_layout_merge_types::OutputSection],
    placements: &mut [Placements],
    inputs: &PassInputs<'_>,
    arch: bald_elf_types::Arch,
) -> anyhow::Result<(PassResult, bald_script_early::defaults::Queries)> {
    let cursor = bald_layout_script_defaults::for_pass(inputs, outsecs, arch);
    let queries = cursor.as_ref().map_or_else(Default::default, |c| c.queries);
    // The first pass reads later symbols as 0, and layout always walks again.
    let unsettled = inputs.previous_symbols.is_none() || arch.relaxes_code();
    let defer = (unsettled || inputs.lld && inputs.layout.sections.classes.is_some()) && !inputs.relocatable;
    let walker = walker::Walker::new(outsecs, placements, (inputs, arch), cursor)?;
    Ok((walker.run(defer, arch)?, queries))
}
