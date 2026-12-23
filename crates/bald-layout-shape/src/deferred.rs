//! A deferred `__tls_get_addr` (`bald_resolve_bind_undefined`) that a
//! reference outlives TLS relaxation.
use bald_args_diagnostics::Diagnostics;
use bald_input_types::FileRef;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_reloc_scan::ScanResult;
use bald_resolve_types::{Definition, Resolution};
use bald_undefined_references::{Locations, lines::LineCache, lld_references};

/// ld.lld settles `__tls_get_addr` to zero like any undefined symbol only
/// warned about, and warns where a reference survives TLS relaxation. The
/// scan recorded the references relaxation consumed; any other live one is
/// reported here and the symbol becomes an ordinary zero.
#[cold]
pub(crate) fn settle_surviving(
    diagnostics: &Diagnostics,
    files: &[FileRef<'_>],
    resolution: &mut Resolution<'_>,
    placements: &[&mut [Placement]],
    scans: &[ScanResult],
) {
    for name in [&b"__tls_get_addr"[..], b"___tls_get_addr", b"__tls_get_offset"] {
        let Some(id) = resolution.lookup_idx(name) else { continue };
        if !matches!(resolution.globals[id.index()].def, Definition::DeferredUndef) {
            continue;
        }
        let mut locations = Locations::default();
        for (file, object) in files.iter().enumerate() {
            let globals = &resolution.file_globals[file];
            if !globals.contains(&id) {
                continue;
            }
            let consumed =
                scans.get(file).and_then(|scan| scan.consumed_deferred.as_deref()).map_or(&[][..], Vec::as_slice);
            for (shndx, header) in object.sections.iter().enumerate() {
                let target = placements[file].get(shndx).map(|placement| placement.out_sec);
                if header.sh_flags & bald_elf_types::SHF_ALLOC == 0
                    || target.is_none_or(|target| target == DROPPED || target == MERGE_SEC || target == EH_FRAME_SEC)
                {
                    continue;
                }
                let Ok(relas) = object.relas_for(shndx) else { continue };
                for rela in relas {
                    let symbol = rela.sym() as usize;
                    if symbol.checked_sub(object.first_global).and_then(|index| globals.get(index)) == Some(&id)
                        && !consumed.contains(&(shndx, rela.r_offset))
                    {
                        locations.push((file, shndx, rela.r_offset), 3);
                    }
                }
            }
        }
        if locations.sites.is_empty() {
            continue;
        }
        let lines = LineCache::default();
        let references = lld_references(files, (&locations, &lines), |name| diagnostics.symbol(name).into());
        diagnostics.warn(format_args!("undefined symbol: {}{references}", diagnostics.symbol(name)));
        resolution.globals[id.index()].def = Definition::WeakUndef;
    }
}
