//! GNU LoongArch merges descriptor accesses with an IE use of the same target.
use anyhow::Result;
use bald_elf_loongarch::{R_LARCH_TLS_IE_HI20, R_LARCH_TLS_IE_PC_HI20, R_LARCH_TLS_IE_PCADD_HI20};
use bald_elf_types::SHF_ALLOC;
use bald_got_types::{GotEntry, GotTarget};
use bald_input_types::{FileId, InputSymbolId, SymbolId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC};
use bald_reloc_records::Relocations;
use bald_reloc_scan::{ScanContext, ScanResult, target_of};
use rustc_hash::FxHashSet;

pub(super) fn marked_ie(relas: &Relocations<'_>, index: usize) -> bool {
    matches!(relas.at(index).rtype(), R_LARCH_TLS_IE_HI20 | R_LARCH_TLS_IE_PC_HI20 | R_LARCH_TLS_IE_PCADD_HI20)
        && super::relaxable(relas, index)
}

pub fn merge(
    context: &ScanContext<'_>,
    placements: &[bald_layout_placement::ScanTargets<'_>],
    demands: &mut [ScanResult],
) -> Result<()> {
    // Reuse the TLS-model bits in existing result padding. Ordinary links
    // inspect one byte per file, without walking GOT demands or allocating.
    if demands.iter().fold(0, |models, result| models | result.i386_tls_models) != 3 {
        return Ok(());
    }
    let mut initial_exec = FxHashSet::<GotTarget>::default();
    for (file, _) in demands.iter().enumerate().filter(|(_, result)| result.i386_tls_models & 1 != 0) {
        let obj = context.inputs.files[file];
        let placed = placements[file];
        for section in placed.indices() {
            let target = placed.get(section).unwrap();
            if matches!(target, DROPPED | MERGE_SEC | EH_FRAME_SEC)
                || context.inputs.common.section_flags[target.output_index()] & SHF_ALLOC == 0
            {
                continue;
            }
            let relas = obj.relas_for(section)?;
            for (_, rela) in relas.iter().enumerate().filter(|(index, _)| marked_ie(relas, *index)) {
                let symbol = rela.sym() as usize;
                let global = (symbol >= obj.first_global)
                    .then(|| context.inputs.common.resolution.file_globals[file][symbol - obj.first_global]);
                let target = target_of(
                    global,
                    InputSymbolId::new(FileId::from_usize_unchecked(file), SymbolId::from_u32(rela.sym())),
                );
                initial_exec.insert(target);
            }
        }
    }
    for result in demands.iter_mut().filter(|result| result.i386_tls_models & 2 != 0) {
        // Both models request the same TLS import. Only the descriptor slot
        // disappears; relax/apply recognize the remaining IE slot.
        result.got.retain(|entry| !matches!(entry, GotEntry::TlsDesc(target) if initial_exec.contains(target)));
    }
    Ok(())
}
