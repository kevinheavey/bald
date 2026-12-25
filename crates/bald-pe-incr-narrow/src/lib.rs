//! Fixed-layout edits retain both snapshots. GNU PE links with section GC
//! reuse the recorded live set only while the inputs' shape still proves it.
use bald_pe_incr::Patched;
use bald_pe_incr_image::image::{self, Image};
use bald_pe_incr_pdb::{PdbInput, PdbWrites};
use bald_pe_incr_state::state::State;
use bald_pe_incremental::incremental;
use std::collections::BTreeMap;

/// Prepare a narrow edit only when the in-slot proof freezes all bindings,
/// relocation fields, type records and contribution lengths. It cannot move
/// sections, change the type/global maps, or introduce interior references.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's inputs")]
pub fn patch<D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    snapshot: Option<&[u8]>,
    changed: &BTreeMap<String, D>,
    removed: &[String],
    (output, gc): (&[u8], bool),
    pdb: Option<&PdbInput<'_>>,
    phase: &mut dyn FnMut(&str),
) -> Option<(Patched, Vec<u8>)> {
    if !removed.is_empty() || !gc && output.len() > 1 << 20 {
        return None;
    }
    let pe = u32::from_le_bytes(output.get(0x3c..0x40)?.try_into().ok()?) as usize;
    let machine = u16::from_le_bytes(output.get(pe + 4..pe + 6)?.try_into().ok()?);
    let pe32 = machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    if !gc && !pe32 {
        return None;
    }
    let snapshot = snapshot?;
    // The output's chunk hashes, which a GC patch's proof reads last.
    let chunks = std::cell::OnceCell::new();
    let chunks_of = || chunks.get_or_init(|| image::chunk_hashes(par, output));
    let digest = || image::digest_of(output.len(), chunks_of());
    let mut parsed = BTreeMap::new();
    let mut plan =
        incremental::prepare_narrow(par, snapshot, changed, output, gc.then_some(&digest), &mut parsed).ok()?;
    if !plan.is_shallow() {
        return None;
    }
    if gc {
        // A changed object can also contain large, unchanged contributions.
        plan.writes.retain(|(at, bytes)| output.get(*at..*at + bytes.len()) != Some(bytes.as_slice()));
    }
    let mut state = State::decode(encoded)?;
    if state.machine != machine
        || incremental::recorded_revision(snapshot) != Some(state.revision)
        || snapshot.get(48..64)? != state.image_hash
    {
        return None;
    }
    let at = pe.checked_add(24 + if pe32 { 96 } else { 112 } + 9 * 8)?;
    let metadata = output.get(at..at.checked_add(16)?)? != [0; 16];
    let headers = if metadata { Some(bald_pe_incr_tables::headers::Headers::parse(output)?) } else { None };
    if let Some(headers) = &headers {
        // CFG table bindings need general replacement when their owner changes.
        if bald_pe_incr_guard::enabled(&state) {
            let (rva, size) = headers.directory::<10>(output)?;
            if rva != 0 && size != 0 {
                let start = usize::try_from(headers.file_offset(u64::from(rva))?).ok()?;
                let end = start.checked_add(size as usize)?;
                if plan.writes.iter().any(|(at, bytes)| *at < end && start < at.saturating_add(bytes.len())) {
                    return None;
                }
            }
        }
    }
    for name in changed.keys() {
        let index = state.objects.iter().position(|o| &o.name == name)?;
        let (object, digest) = parsed.remove(name)?;
        // Only the general patch rewrites exports (`bald_pe_incr_export_patch`).
        let (recorded, automatic) =
            state.exports.as_deref().map_or((&[][..], false), |e| (e.of(index as u32), e.automatic));
        if bald_pe_incr_export_state::export_values(&object, automatic).ne(recorded.iter().map(Vec::as_slice)) {
            return None;
        }
        let roles = bald_pe_comdat::comdat_info(&object).ok()?;
        let keys = bald_pe_incr_model::keys::section_keys(par, &object, &roles);
        let mut section = bald_pe_incr_model::keys::first_by_key(&keys, Vec::as_slice);
        for slot in &state.objects[index].detail.as_ref()?.sections {
            let si = section(&slot.key)?;
            if slot.len != u64::from(object.sections[si].size_of_raw_data) {
                return None;
            }
        }
        state.objects[index].digest = digest;
    }
    let (mut plan, pdb) = match pdb {
        None => (plan.into_image(), None),
        Some(pdb) => {
            let reader = bald_pe_pdb::PatchReader::new(pdb.bytes)?;
            let at = reader.guid_offset()?;
            let old_guid = pdb.bytes.get(at..at + 16)?;
            let tables = pdb.uses?;
            let mut uses = bald_pdb_uses::uses::Uses::decode(tables.types(), tables.globals(), old_guid)?;
            let (plan, writes) = incremental::prepare_pdb(par, plan, pdb.bytes, pdb.page_size, phase).ok()?;
            let guid = plan.guid;
            (
                plan,
                Some(PdbWrites {
                    writes: writes.writes,
                    len: writes.len,
                    states: Vec::new(),
                    uses: Some(uses.table_writes(guid)),
                }),
            )
        }
    };
    let mut image = Image::new(output);
    for (at, bytes) in &plan.writes {
        image.write(*at, bytes).ok()?;
    }
    if let Some(headers) = &headers {
        plan.writes.extend(bald_pe_incr_metadata::fixed::repair(&mut state, headers, &mut image).ok()?);
    }
    image.discard_unchanged_pages();
    if let Some(write) = image.refresh_pe_checksum().ok()? {
        plan.writes.push(write);
    }
    if !plan.writes.is_empty() {
        state.image_hash = image.digest(par, if gc { chunks_of() } else { &[] });
    }
    state.revision = bald_input_cache_format::PeRevision(bald_cache_generation::fresh());
    let mut snapshot = plan.snapshot;
    incremental::bind_revision(&mut snapshot, state.revision)?;
    let snapshot = incremental::finish_snapshot_digest(snapshot, state.image_hash);
    phase("pe-narrow");
    Some((
        Patched {
            extra_inputs: Vec::new(),
            absolute: None,
            revision: state.revision,
            writes: plan.writes,
            len: output.len(),
            pdb,
            exports: None,
            state: state.tail(),
        },
        snapshot,
    ))
}
