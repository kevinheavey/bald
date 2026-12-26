mod ordinary;
use bald_coff::CoffObject;
use bald_coff_types::align_of_characteristics;
use bald_par::ParIteratorExt;
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::FIXED_RUN;
use bald_pe_incr_model::keys::{section_key, selected_keys};
use bald_pe_incr_ordered_state::{
    ActiveGroups, NonEmptyGroups, OrderedGroup, Owner, OwnerBlock, PendingRow, Proof, tracked_group,
};
use bald_pe_incr_refs::policy::fixed_position;
use bald_pe_write_prepare::Prepared;
use rayon::prelude::*;

// Same source traversal as ordinary cold-object runs. Default inputs allocate
// no ordered-group rows, shapes or key tables.
type Run = (u32, u64, u64, u32, bool);
pub type Runs = Vec<Vec<(u32, u64, u64)>>;
#[derive(Default)]
struct Capture {
    runs: Vec<Run>,
    blocks: Vec<OwnerBlock>,
    owners: Vec<Owner<NonEmptyGroups>>,
}
/// How many of an object's associative keys are found one at a time, each by a
/// pass over the sections before it.
const SINGLE: usize = 32;

fn exception_records(name: &[u8]) -> bool {
    bald_coff_types::section_family::is_pdata(name)
}

pub fn record(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    hot: &[bool],
    registries: &[Vec<u8>],
) -> (Runs, Proof<'static>) {
    if registries.is_empty()
        && !prepared.out_index.contains_key(b".tls".as_slice())
        && !prepared.out_index.contains_key(b".CRT".as_slice())
    {
        return (ordinary::runs(par, objects, prepared, hot), Proof::default());
    }
    let mut captured = par
        .iter(objects)
        .enumerate()
        .fold_par(Capture::default, |par, mut capture, (oi, object)| {
            let mut rows: [Vec<PendingRow>; 2] = std::array::from_fn(|_| Vec::new());
            let placements = &prepared.placements[oi];
            let mut present = ActiveGroups::default();
            for (si, placement) in placements.iter().enumerate() {
                if placement.dropped() || placement.folded {
                    continue;
                }
                let name = object.section_name_at(si);
                if exception_records(name) {
                    continue;
                }
                let header = &object.sections[si];
                let size = if hot[oi] {
                    bald_pe_write_plan::incremental_slot(object, si)
                } else {
                    bald_pe_write_plan::cold_slot(object, si)
                };
                let fixed = fixed_position(name);
                // Spare null entries have no source file to reload during reflow.
                if !bald_coff_types::SyntheticObject::Incremental.is(&object.name)
                    && let Some(id) = tracked_group(name, registries)
                {
                    present.insert(id);
                    rows[id.index()].push(PendingRow {
                        owner: oi as u32,
                        ordinal: si as u32,
                        output: placement.out.index() as u32,
                        alignment: align_of_characteristics(header.characteristics) as u32,
                        offset: placement.off,
                        len: size,
                        key: Vec::new(),
                        name: name.to_vec(),
                        definitions: Vec::new(),
                    });
                }
                if size != 0 {
                    capture.runs.push((
                        placement.out.index() as u32,
                        placement.off,
                        placement.off + size,
                        oi as u32,
                        fixed,
                    ));
                }
            }
            if let Some(mut groups) = NonEmptyGroups::new(present) {
                // Raw geometry includes discarded siblings too. It excludes file
                // offsets, code bytes and unrelated sections, so ordinary body
                // edits preserve these proofs.
                let mut targets = vec![None; object.sections.len()];
                for (id, rows) in rows.iter().enumerate() {
                    for (at, row) in rows.iter().enumerate() {
                        targets[row.ordinal as usize] = Some((id, at));
                    }
                }
                for symbol in object.symbols.iter() {
                    if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                        && symbol.section_number > 0
                        && let Some((id, at)) = targets[symbol.section_number as usize - 1]
                    {
                        rows[id][at]
                            .definitions
                            .push((bald_pe_incr_ordered_state::symbol_key(object.symbol_name(&symbol)), symbol.value));
                    }
                }
                for section in bald_pe_incr_refs::policy::private_uses(object, |section| targets[section].is_some()) {
                    if let Some((id, at)) = targets[section] {
                        let key = bald_pe_incr_ordered_state::private_use_key(oi as u32);
                        rows[id][at].definitions.push((key, 0));
                    }
                }
                let comdats = &prepared.comdats[oi];
                let tracked: Vec<_> = (0..object.sections.len())
                    .filter_map(|si| Some((si, tracked_group(object.section_name_at(si), registries)?)))
                    .collect();
                // Single-key lookups count earlier siblings. If many
                // associative rows need keys, gather them together, along
                // with exactly their ancestors.
                let many = tracked
                    .iter()
                    .filter(|&&(si, _)| {
                        matches!(comdats[si], Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))
                    })
                    .nth(SINGLE)
                    .is_some();
                let mut keys = many.then(|| selected_keys(par, object, comdats, tracked.iter().map(|&(si, _)| si)));
                let mut ordinals = std::collections::BTreeMap::<&[u8], usize>::new();
                let mut bytes: [Vec<u8>; 2] = std::array::from_fn(|_| Vec::new());
                for (si, id) in tracked {
                    let header = &object.sections[si];
                    let name = object.section_name_at(si);
                    groups.insert(id);
                    bald_cache_codec::write_blob(&mut bytes[id.index()], name);
                    let key = if let Some(keys) = &mut keys {
                        std::mem::take(&mut keys[si])
                    } else {
                        let ordinal = if bald_pe_incr_model::keys::numbered(comdats[si]) {
                            let next = ordinals.entry(name).or_default();
                            let value = *next;
                            *next += 1;
                            value
                        } else {
                            0
                        };
                        section_key(par, object, comdats, si, ordinal)
                    };
                    bald_cache_codec::write_blob(&mut bytes[id.index()], &key);
                    if let Some((id, at)) = targets[si] {
                        rows[id][at].key = key;
                    }
                    for value in [header.size_of_raw_data, header.virtual_size, header.characteristics] {
                        bytes[id.index()].extend_from_slice(&value.to_le_bytes());
                    }
                }
                let shapes = bytes.map(|bytes| {
                    if bytes.is_empty() { [0; 16] } else { twox_hash::XxHash3_128::oneshot(&bytes).to_le_bytes() }
                });
                for (id, rows) in OrderedGroup::ALL.into_iter().zip(rows) {
                    if !rows.is_empty() {
                        let rows: Vec<_> = rows.into_iter().map(PendingRow::finish).collect();
                        capture.blocks.push(OwnerBlock::record(id, oi as u32, rows.iter()));
                    }
                }
                capture.owners.push(Owner { id: oi as u32, groups, shapes });
            }
            capture
        })
        .reduce(Capture::default, |mut a, mut b| {
            a.runs.append(&mut b.runs);
            a.owners.append(&mut b.owners);
            a.blocks.append(&mut b.blocks);
            a
        });
    par.sort_unstable_by_key(&mut captured.runs, |row| (row.0, row.1));
    captured.owners.sort_unstable_by_key(|owner| owner.id);
    let mut runs = vec![Vec::new(); objects.len()];
    let mut i = 0;
    while i < captured.runs.len() {
        let (out, start, mut end, owner, fixed) = captured.runs[i];
        let mut j = i + 1;
        while j < captured.runs.len()
            && captured.runs[j].0 == out
            && captured.runs[j].3 == owner
            && captured.runs[j].4 == fixed
            && captured.runs[j].1 <= end + 64
        {
            end = end.max(captured.runs[j].2);
            j += 1;
        }
        runs[owner as usize].push((out | if fixed { FIXED_RUN } else { 0 }, start, end - start));
        i = j;
    }
    (
        runs,
        Proof::from_blocks(
            captured.blocks,
            bald_pe_incr_ordered_state::OrderedOwners::checked(&captured.owners)
                .expect("one sorted record per COFF input"),
        ),
    )
}
