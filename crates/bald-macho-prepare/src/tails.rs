//! Share NUL-terminated suffixes after exact folding, liveness and alignment
//! reconciliation. A suffix uses an interior placement, never an ICF identity.
use super::atoms::Plan;
use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_section_renames::Routing;
use rustc_hash::FxHashMap;

pub(super) fn merge(objects: &mut [MachoObject], plan: &mut Plan, separate: bool, routing: &Routing<'_>) {
    let mut strings = Vec::new();
    for (oi, obj) in objects.iter().enumerate() {
        for (si, sec) in obj.sections.iter().enumerate() {
            if sec.sect_type() != bald_macho_types::S_CSTRING_LITERALS || sec.size == 0 || !sec.relocs.is_empty() {
                continue;
            }
            let id = AtomId::from_indices_unchecked(oi, si);
            if plan.folds.contains_key(&id) || plan.live.as_ref().is_some_and(|live| live.get(id) != Some(true)) {
                continue;
            }
            let Some(bytes) = obj.section_bytes(sec).strip_suffix(&[0]) else { continue };
            let (segment, section) = bald_macho_literal_fold::literal_names(&sec.segname, &sec.sectname, separate);
            strings.push((routing.input(segment, section), bytes, id, sec.align_pow2));
        }
    }
    // As in ld64.lld, compare from the last character, longer first on
    // a common suffix. A single pass then sees each superstring first.
    strings.sort_unstable_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| {
                a.1.iter()
                    .rev()
                    .zip(b.1.iter().rev())
                    .find_map(|(x, y)| (x != y).then(|| x.cmp(y)))
                    .unwrap_or_else(|| b.1.len().cmp(&a.1.len()))
            })
            .then(a.2.cmp(&b.2))
    });
    let mut tails = FxHashMap::default();
    let mut owner: Option<usize> = None;
    for (i, &(namespace, bytes, atom, align)) in strings.iter().enumerate() {
        let Some(&(_, longer, kept, _)) =
            owner.map(|index| &strings[index]).filter(|entry| entry.0 == namespace && entry.1.ends_with(bytes))
        else {
            owner = Some(i);
            continue;
        };
        let within = (longer.len() - bytes.len()) as u64;
        if within.is_multiple_of(1u64 << align) {
            tails.insert(atom, (kept, within, align));
        }
    }
    drop(strings);
    if tails.is_empty() {
        return;
    }
    // Redirect exact duplicates too. Placement visits folds in input order,
    // so no chain may rely on an intermediate atom already being placed.
    let aliases: Vec<_> = plan
        .folds
        .iter()
        .filter_map(|(atom, to)| tails.get(&to).map(|&(kept, within, _)| (atom, kept, within)))
        .collect();
    for (atom, kept, within) in aliases {
        plan.folds.insert(atom, kept);
        plan.offsets.push((atom, within));
    }
    for (atom, (kept, within, align)) in tails {
        let sec = &mut objects[kept.object().index()].sections[kept.section().index()];
        sec.align_pow2 = sec.align_pow2.max(align);
        plan.folds.insert(atom, kept);
        plan.offsets.push((atom, within));
    }
}
