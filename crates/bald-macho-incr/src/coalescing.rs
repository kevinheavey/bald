//! References that require dyld lookup cannot be patched as local relocations.
use crate::patch::PatchRequest;
use bald_macho_core::{ImportRef, import_ref_kind, is_tlvp_reloc};
use bald_macho_ids::{AtomId, InputSymbolId};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_state::StateView;
use bald_macho_types::{ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_UNSIGNED};
use rustc_hash::FxHashSet;

/// Whether dyld binds the image's own exports by flat lookup.
pub(crate) fn flat(request: &PatchRequest<'_, '_, '_>, image: &OutputImage) -> bool {
    let flags = u32::from_le_bytes(image.head[24..28].try_into().unwrap_or_default());
    request.symbols.header_symbol != b"__mh_execute_header" && flags & 0x80 == 0
}

pub(crate) fn check(
    request: &PatchRequest<'_, '_, '_>,
    image: &OutputImage,
    state: &StateView<'_>,
    mini: &Mini,
    trie: &[u8],
    old_trie: &[u8],
) -> Result<(), String> {
    let flags = u32::from_le_bytes(image.head[24..28].try_into().unwrap_or_default());
    let flat = flat(request, image);
    if !flat && flags & 0x8000 == 0 {
        return Ok(());
    }
    let existing_got: FxHashSet<_> = if flat || flags & 0x10000 != 0 {
        state.local_got().map(|(name, _)| name.as_bytes()).collect()
    } else {
        FxHashSet::default()
    };
    let mut weak = FxHashSet::default();
    for (oi, object) in mini.objects.iter().enumerate() {
        for (si, section) in object.sections.iter().enumerate() {
            if mini.placements.get(AtomId::from_indices_unchecked(oi, si)).is_none()
                || (section.in_segment(bald_macho_types::Segment::Dwarf)
                    || section.in_segment(bald_macho_types::Segment::Ld))
                || section.is_section(bald_macho_types::SectionKind::EhFrame)
            {
                continue;
            }
            for r in &section.relocs {
                let kind = import_ref_kind(mini.arch, r.r_type());
                let pointer = matches!(r.r_type(), ARM64_RELOC_UNSIGNED | ARM64_RELOC_AUTHENTICATED_POINTER);
                if !r.is_extern() || !(kind.is_some() || pointer || is_tlvp_reloc(mini.arch, r.r_type())) {
                    continue;
                }
                let name_id = mini.object_names.get(InputSymbolId::from_indices_unchecked(oi, r.symbolnum() as usize));
                let name = mini.names.get(name_id);
                let Some(export_flags) = bald_macho_incr_exports::flags(trie, name)? else {
                    continue;
                };
                let retained = match kind {
                    Some(ImportRef::Got) => existing_got.contains(name),
                    Some(ImportRef::Call) => !flat && mini.imports.weak_stub.contains_key(&name_id),
                    // A thread-local's existing cell is read; no cell is made.
                    None => !pointer && mini.imports.tlv.contains_key(&name_id),
                };
                if retained && bald_macho_incr_exports::flags(old_trie, name)? == Some(export_flags) {
                    continue;
                }
                if flat {
                    return Err("changed references need flat-namespace dyld lookup".into());
                }
                if export_flags & 4 != 0 {
                    weak.insert(name.to_vec());
                }
            }
        }
    }
    if weak.is_empty() { Ok(()) } else { Err("changed references need weak dyld coalescing".into()) }
}
