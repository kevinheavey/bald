use bald_input_types::{FileRef, GlobalId};
use bald_layout_dyn_common::binding::BindingPolicy;
use bald_layout_types::{GlobalSet, ImportKind};
use bald_reloc_scan::ScanResult;
use bald_resolve_types::Resolution;
use rustc_hash::FxHashSet;
pub fn local_ifuncs(
    files: &[FileRef],
    resolution: &Resolution,
    binding: BindingPolicy<'_>,
    preemptible: &GlobalSet,
    demands: &[ScanResult],
) -> FxHashSet<GlobalId> {
    let mut local: FxHashSet<GlobalId> =
        preemptible.iter().filter(|&id| !binding.preemptible_export::<false>(files, resolution, id)).collect();
    for demand in demands {
        for &(id, kind) in &demand.imports {
            if matches!(kind, ImportKind::PltCall)
                && !files.first().is_some_and(|file| {
                    file.e_machine == bald_elf_types::EM_ARM || file.e_machine == bald_elf_types::EM_PPC64
                })
            {
                local.remove(&id);
            }
        }
    }
    local
}
pub fn retain_calls(old: &[ScanResult], new: &mut [ScanResult], local: &FxHashSet<GlobalId>) {
    for (old, new) in old.iter().zip(new) {
        new.imports.extend(
            old.imports.iter().copied().filter(|(id, kind)| matches!(kind, ImportKind::PltCall) && local.contains(id)),
        );
        new.notoc_plt |= old.notoc_plt;
    }
}
