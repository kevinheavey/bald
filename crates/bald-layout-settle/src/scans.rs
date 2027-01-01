use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_elf_types::Arch;
use bald_input_types::{FileRef, InputSectionId, SectionRelocationId};
use bald_layout_placement::Placement;
use bald_layout_script_types::EhFrames;
use bald_resolve_types::Resolution;
use rayon::prelude::*;

#[inline]
pub fn collect(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef],
    resolution: &Resolution,
    placements: &[&mut [Placement]],
    policy: bald_eh_frame_policy::Policy,
    (arch, branches, unwind, serial): (Arch, bool, &[InputSectionId], bool),
) -> (Result<EhFrames>, Result<Vec<Vec<SectionRelocationId>>>) {
    bald_join::join(
        par,
        serial,
        |par| {
            debug_assert_eq!(bald_eh_frame::input_sections(par, placements), unwind);
            if !unwind.is_empty() {
                let eh = bald_eh_frame::collect_inputs(par, diagnostics, files, resolution, placements, policy, unwind);
                diagnostics.report_later();
                eh
            } else {
                Ok(Default::default())
            }
        },
        |par| {
            if !branches {
                return Ok(Vec::new());
            }
            let targets = || {
                par.iter(files)
                    .zip(placements)
                    .map(|(obj, placed)| bald_reloc_jump_sites::has_jump_target(arch, obj, placed))
                    .try_reduce(|| false, |a, b| Ok(a || b))
            };
            if !targets()? {
                return Ok(Vec::new());
            }
            par.iter(files)
                .zip(placements)
                .map(|(obj, placed)| bald_reloc_jump_sites::jump_sites(arch, obj, placed))
                .collect()
        },
    )
}
