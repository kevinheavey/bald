//! Reflow only ordered TLS/callback groups whose source geometry changed.
use bald_pe_incr_sections::backing;
mod bounds;
pub mod content;
pub mod moved;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_UNINITIALIZED_DATA, align_of_characteristics};
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::{SectionState, keys::section_keys};
use bald_pe_incr_ordered_state::{
    ActiveGroups, CALLBACKS, MovableOwners, OrderedGroup, Owner, PendingRow, Row, TLS, TableExtent, group, namespace,
    tracked_group,
};
use bald_pe_incr_state::state::State;
use bald_relink_reason::{Decline, Kind};
use rustc_hash::{FxHashMap, FxHashSet};

fn geometry(oi: usize, object: &CoffObject<'_>, keys: &[Vec<u8>], registries: &[Vec<u8>]) -> Owner {
    let mut bytes: [Vec<u8>; 2] = std::array::from_fn(|_| Vec::new());
    let mut groups = ActiveGroups::default();
    for (si, header) in object.sections.iter().enumerate() {
        let name = object.section_name_at(si);
        if let Some(id) = tracked_group(name, registries) {
            groups.insert(id);
            bald_cache_codec::write_blob(&mut bytes[id.index()], name);
            bald_cache_codec::write_blob(&mut bytes[id.index()], &keys[si]);
            for value in [header.size_of_raw_data, header.virtual_size, header.characteristics] {
                bytes[id.index()].extend_from_slice(&value.to_le_bytes());
            }
        }
    }
    Owner {
        id: oi as u32,
        groups,
        shapes: bytes.map(|b| if b.is_empty() { [0; 16] } else { twox_hash::XxHash3_128::oneshot(&b).to_le_bytes() }),
    }
}

/// Whether section `si` of object `oi` is a COMDAT copy the image takes from
/// another object: its leader, through any associations, is a name another
/// object defines.
fn elsewhere(state: &State, (oi, object): (usize, &CoffObject<'_>), roles: &[Option<Comdat>], mut si: usize) -> bool {
    for _ in 0..roles.len() {
        match roles.get(si).copied().flatten() {
            Some(Comdat::Leader { key, .. }) => {
                let key = bald_pe_incr_state::state::name_key(key.name(object));
                return matches!(state.resolve_key(key), Some(bald_pe_incr_model::Resolved::Defined { .. }))
                    && state.names.search(key).is_ok_and(|at| state.names.owner(at).is_some_and(|o| o as usize != oi));
            }
            Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => si = parent.index(),
            _ => return false,
        }
    }
    false
}

/// Request all unchanged contributors before attempting a changed group. The
/// driver reads them through its existing digest-proved source loader.
pub fn affected(
    par: &bald_par::Par,
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
) -> Result<Vec<u32>, Decline> {
    if state.ordered.is_none() {
        if !objects
            .iter()
            .any(|(_, o)| (0..o.sections.len()).any(|si| tracked_group(o.section_name_at(si), &state.groups).is_some()))
        {
            return Ok(Vec::new());
        }
        state.ordered =
            Some(Box::new(bald_pe_incr_ordered_state::Groups::new(bald_pe_incr_ordered_state::Proof::default())));
    }
    let groups = state.ordered.as_ref().unwrap();
    let mut active = ActiveGroups::default();
    for (oi, object) in objects {
        let old = groups.owner(*oi as u32).ok_or("ordered owner proof is unreadable")?;
        if old.is_none() && !(0..object.sections.len()).any(|si| group(object.section_name_at(si)).is_some()) {
            continue;
        }
        let roles = bald_pe_comdat::comdat_info(object).map_err(|e| e.to_string())?;
        // An object the full link recorded no owner for placed no grouped
        // section: its copies of COMDATs (a static initializer's `.CRT$XCU`
        // beside an inline variable) were another object's. Still so, it
        // stays out of the groups.
        if old.is_none()
            && (0..object.sections.len())
                .filter(|&si| tracked_group(object.section_name_at(si), &state.groups).is_some())
                .all(|si| elsewhere(state, (*oi, object), &roles, si))
        {
            continue;
        }
        let keys = state.section_keys.get(*oi, object.data, || section_keys(par, object, &roles));
        let now = geometry(*oi, object, &keys, &state.groups);
        for id in OrderedGroup::ALL {
            if old.map_or([0; 16], |o| o.shapes[id.index()]) != now.shapes[id.index()] {
                active.insert(id);
            }
        }
    }
    // GNU's CRT markers are linker-script symbols whose users may be in cold
    // objects. Body edits retain their coordinates; changing table geometry
    // needs the full script-symbol replay before those users can be rebound.
    if active.contains(CALLBACKS)
        && state.symtab_policy.first().copied().unwrap_or(0) & 8 != 0
        && state.merges.iter().any(|(name, out)| name == b".CRT" && state.outputs[*out as usize].name == b".rdata")
    {
        return Err("GNU CRT geometry changed its linker-script bounds".into());
    }
    let cold_ordered = objects
        .iter()
        .any(|(oi, _)| state.objects[*oi].detail.is_none() && groups.owner(*oi as u32).flatten().is_some());
    if active.is_empty() && !cold_ordered {
        return Ok(Vec::new());
    }
    let participants =
        groups.participants(active, state.objects.len()).ok_or("ordered participant proof is unreadable")?;
    let mut missing: Vec<_> = participants.into_iter().filter(|oi| !state.in_patch.contains(&(*oi as usize))).collect();
    if !missing.is_empty() && !active.callbacks_only() {
        missing.sort_unstable();
        return Ok(missing);
    }
    let mut previous = Vec::new();
    for id in OrderedGroup::ALL {
        let mut rows = if active.contains(id) {
            groups.proof.rows(id).ok_or("ordered placement proof is unreadable")?
        } else {
            let mut rows = Vec::new();
            for (oi, _) in objects.iter().filter(|(oi, _)| state.objects[*oi].detail.is_none()) {
                rows.extend(
                    groups.proof.owner_rows(*oi as u32, id).ok_or("ordered owner placement proof is unreadable")?,
                );
            }
            rows
        };
        rows.retain(|row| !groups.updates.contains_key(&row.owner));
        for rows_by_group in groups.updates.values().map(|update| &update.rows) {
            rows.extend(rows_by_group[id.index()].iter().cloned());
        }
        if rows.iter().any(|r| r.owner as usize >= state.objects.len() || r.output as usize >= state.outputs.len()) {
            return Err("ordered contribution has invalid ownership".into());
        }
        rows.retain(|row| {
            active.contains(id)
                || state.in_patch.contains(&(row.owner as usize)) && state.objects[row.owner as usize].detail.is_none()
        });
        // One object can have tens of thousands of both rows and sections: the first of a key counts.
        let mut slots: FxHashMap<u32, FxHashMap<&[u8], &SectionState>> = FxHashMap::default();
        for row in &mut rows {
            let object = state.objects.get(row.owner as usize).ok_or("ordered contributor is missing")?;
            if let Some(detail) = &object.detail {
                let by_key = || detail.sections.iter().rev().map(|s| (s.key.as_slice(), s)).collect();
                let slot = slots.entry(row.owner).or_insert_with(by_key).get(row.key.as_slice());
                let slot = slot.ok_or("ordered contribution has no current slot")?;
                row.output = slot.out;
                row.offset = slot.off;
                row.len = slot.capacity;
            }
        }
        previous.extend(rows);
    }
    // Unchanged owners keep out of the patch, their rows copied where the
    // projection puts them (`moved`), unless that would move what only
    // their objects can lay out.
    let movable = match MovableOwners::prove(active, missing) {
        Ok(proof) => proof,
        Err(replay) => return Ok(replay),
    };
    let groups = state.ordered.as_mut().unwrap();
    groups.active = active;
    groups.previous = previous;
    groups.moved = movable;
    groups.moves.clear();
    Ok(Vec::new())
}

/// Apply the same name/input/section ordering as the full writer, keeping
/// TLS within its mapped extent and callbacks within their owned reserve.
pub fn project(
    par: &bald_par::Par,
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
    headers: &bald_pe_incr_tables::headers::Headers,
    image: &mut bald_pe_incr_image::image::Image<'_>,
) -> Result<Option<bald_pe_incr_tables::headers::Headers>, Decline> {
    let Some(groups) = state.ordered.as_ref().filter(|g| !g.active.is_empty()) else {
        return Ok(None);
    };
    let active = groups.active;
    // The table is laid out from its objects' own entries, and cleared: a
    // copy kept for another object is none of them.
    if let Some(row) = groups.previous.iter().find(|row| {
        group(&row.name).is_some_and(|id| active.contains(id))
            && row.definitions.iter().any(|(key, _)| state.stand_ins.binary_search_by_key(key, |entry| entry.0).is_ok())
    }) {
        return Err(format!(
            "ordered table {} holds a COMDAT copy that stands for another object's",
            String::from_utf8_lossy(namespace(&row.name))
        )
        .into());
    }
    let mut rows: [Vec<PendingRow>; 2] = std::array::from_fn(|_| Vec::new());
    let mut shapes = Vec::new();
    let mut reshaped = FxHashSet::default();
    for (oi, object) in objects {
        let roles = bald_pe_comdat::comdat_info(object).map_err(|e| e.to_string())?;
        // As placed: those of before `bald_pe_incr_live::reduce`, whose
        // discarded sections would be numbered among their namesakes.
        let keys = state.section_keys.get(*oi, object.data, || section_keys(par, object, &roles));
        let detail = state.objects[*oi].detail.as_ref().ok_or("ordered source has no placement record")?;
        let old: FxHashMap<&[u8], &SectionState> = detail.sections.iter().map(|s| (s.key.as_slice(), s)).collect();
        let own: FxHashSet<_> = detail.pinned.iter().map(|p| p.key).collect();
        let born = state.objects[*oi].is_unrecorded() && bald_rustc_unit_name::is_unit(&object.name);
        let keep = bald_pe_incr_select::selection(par, (object, born), &roles, &keys, &old, &own, state, None)?;
        let shape = geometry(*oi, object, &keys, &state.groups);
        let recorded = groups.owner(*oi as u32).ok_or("ordered owner is unreadable")?;
        if recorded != Some(shape) {
            reshaped.insert(*oi as u32);
        }
        if !shape.groups.is_empty() || recorded.is_some() {
            shapes.push(shape);
        }
        let mut targets = vec![None; object.sections.len()];
        for (si, header) in object.sections.iter().enumerate() {
            let name = object.section_name_at(si);
            let Some(id) = tracked_group(name, &state.groups) else {
                continue;
            };
            if keep[si] != Some(true) {
                continue;
            }
            let len = u64::from(header.contribution_size());
            // A row the same size keeps the slot it had, so the rest of its
            // table stays put. A CRT initializer table entry keeps it when it
            // shrinks too, the null pointers past it skipped as the CRT skips
            // them. The loader stops at the first null TLS callback
            // (`.CRT$XL*`), and other registries are read as packed arrays.
            let len = match old.get(keys[si].as_slice()) {
                Some(slot) if slot.len == len => len.max(slot.capacity),
                Some(slot) if null_skipping(name) => len.max(slot.capacity),
                _ => len,
            };
            targets[si] = Some((id, rows[id.index()].len()));
            rows[id.index()].push(Row {
                owner: *oi as u32,
                ordinal: si as u32,
                output: 0,
                alignment: align_of_characteristics(header.characteristics) as u32,
                offset: 0,
                len,
                key: keys[si].clone(),
                name: name.to_vec(),
                definitions: Vec::new(),
            });
        }
        for section in bald_pe_incr_refs::policy::private_uses(object, |section| targets[section].is_some()) {
            if let Some((id, at)) = targets[section] {
                rows[id.index()][at].definitions.push((bald_pe_incr_ordered_state::private_use_key(*oi as u32), 0));
            }
        }
        for symbol in object.symbols.iter() {
            if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && symbol.section_number > 0
                && let Some((id, at)) = targets[symbol.section_number as usize - 1]
            {
                rows[id.index()][at]
                    .definitions
                    .push((bald_pe_incr_ordered_state::symbol_key(object.symbol_name(&symbol)), symbol.value));
            }
        }
    }
    let mut rows: [Vec<Row>; 2] = rows.map(|block| block.into_iter().map(PendingRow::finish).collect());
    let moved = |row: &&Row| groups.moved.contains(row.owner);
    rows[CALLBACKS.index()].extend(groups.previous.iter().filter(moved).cloned());
    let rank = selection_rank(state);
    let mut extents = groups.extents;
    let mut named_extents = groups.named_extents.clone();
    let mut updated = None;
    for id in OrderedGroup::ALL {
        if !active.contains(id) {
            continue;
        }
        let mut tables: std::collections::BTreeMap<Vec<u8>, (Vec<Row>, Vec<&Row>)> = Default::default();
        for row in std::mem::take(&mut rows[id.index()]) {
            tables.entry(namespace(&row.name).to_vec()).or_default().0.push(row);
        }
        for row in groups.previous.iter().filter(|r| group(&r.name) == Some(id)) {
            tables.entry(namespace(&row.name).to_vec()).or_default().1.push(row);
        }
        for (table, (mut table_rows, old)) in tables {
            let before: FxHashMap<(u32, u32), &Row> = old.iter().map(|row| ((row.owner, row.ordinal), *row)).collect();
            // A table whose rows are all the ones it had stays as the full
            // link laid it out. Sorting it again by owner need not give that
            // order: a GNU import library's head member sorts before its
            // entries, though it is pulled after them.
            if table_rows.len() == old.len()
                && table_rows.iter().all(|row| {
                    before
                        .get(&(row.owner, row.ordinal))
                        .is_some_and(|was| was.name == row.name && was.len == row.len && was.alignment == row.alignment)
                })
            {
                for row in &mut table_rows {
                    let was = before[&(row.owner, row.ordinal)];
                    (row.output, row.offset) = (was.output, was.offset);
                }
                rows[id.index()].extend(table_rows);
                continue;
            }
            let mut extent = if id == TLS {
                extents[0]
            } else if table == b".CRT" {
                extents[1]
            } else {
                named_extents.remove(&table)
            };
            // A registry table is laid out again: only its own entries may
            // lie in its old extent. Another contribution between them (the
            // linker's own import descriptors amid a GNU import library's
            // `.idata$N` pieces) would be lost. The CRT table's spare null
            // entries are the reflow's own.
            if id == CALLBACKS && table != b".CRT" && interleaved(&old, state) {
                return Err(format!(
                    "ordered table {} interleaves a contribution it does not own",
                    String::from_utf8_lossy(&table)
                )
                .into());
            }
            let output = match old.first() {
                Some(row) => row.output,
                None => bald_pe_incr_model::output_named(&state.outputs, &state.merges, &table)
                    .ok_or("new ordered group has no output placement")?,
            };
            if old.iter().any(|r| r.output != output) {
                return Err("ordered group spans output sections".into());
            }
            let (barrier, pure) = if id == TLS { bounds::limit(state, output, &old) } else { (u64::MAX, false) };
            if old.iter().any(|r| r.offset.saturating_add(r.len) > barrier) {
                return Err("ordered group has an overlapping foreign contribution".into());
            }
            let out = &mut state.outputs[output as usize];
            let (start, old_end) = match extent {
                Some(saved) if saved.output() == output => saved.bounds(),
                Some(_) => return Err("ordered storage changed output section".into()),
                None => (
                    old.iter().map(|r| r.offset).min().unwrap_or(0),
                    old.iter().map(|r| r.offset + r.len).max().unwrap_or(0),
                ),
            };
            if let Some(rank) = &rank {
                // Owners outside the selection (the linker's own objects) keep
                // their place after it, but not among selected owners' entries
                // of the same name, where no order is known.
                let key = |row: &Row| rank.get(&row.owner).map_or((1, row.owner), |&at| (0, at));
                table_rows.sort_by(|a, b| (&a.name, key(a), a.ordinal).cmp(&(&b.name, key(b), b.ordinal)));
                if table_rows.chunk_by(|a, b| a.name == b.name).any(|rows| {
                    rows.iter().any(|row| rank.contains_key(&row.owner))
                        && rows.iter().any(|row| !rank.contains_key(&row.owner))
                }) {
                    return Err(
                        "an ordered entry of an unselected owner shares its name with a reordered selection's".into()
                    );
                }
            } else {
                // A full link sorts a table by name unless its script keeps
                // input order (GNU's `.xdata`, `.pdata`): the table it laid
                // out says which.
                let mut laid: Vec<&Row> = old.clone();
                // Empty rows at one offset say nothing of their order.
                laid.sort_unstable_by(|a, b| (a.offset, a.len != 0, &a.name).cmp(&(b.offset, b.len != 0, &b.name)));
                if laid.windows(2).all(|pair| pair[0].name <= pair[1].name) {
                    table_rows.sort_by(|a, b| (&a.name, a.owner, a.ordinal).cmp(&(&b.name, b.owner, b.ordinal)));
                } else {
                    table_rows.sort_by_key(|row| (row.owner, row.ordinal));
                }
                // Entries no changed object reshaped keep the order the full
                // link gave them; an empty one at an offset goes before the
                // entry that starts there, as only that order places it so.
                let kept = table_rows
                    .iter()
                    .filter(|row| !reshaped.contains(&row.owner))
                    .filter_map(|row| before.get(&(row.owner, row.ordinal)))
                    .map(|was| (was.offset, was.len != 0));
                if !kept.is_sorted() {
                    return Err("a reflow would reorder an ordered table's unchanged entries".into());
                }
            }
            let rva = out.rva;
            let place = |rows: &mut [Row], start: u64| -> u64 {
                let mut at = start;
                for row in rows {
                    at = (rva + at).next_multiple_of(u64::from(row.alignment)) - rva;
                    row.output = output;
                    row.offset = at;
                    at += row.len;
                }
                at
            };
            let mut end = place(&mut table_rows, start);
            if id == CALLBACKS {
                let current = updated.as_ref().unwrap_or(headers);
                let (number, _) = current.section_at(out.rva).ok_or("callback output header is absent")?;
                let initialized = old.iter().any(|r| moved(r) && r.len != 0)
                    || objects.iter().any(|(_, object)| {
                        object.sections.iter().enumerate().any(|(si, h)| {
                            namespace(object.section_name_at(si)) == table.as_slice()
                                && h.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                                && h.size_of_raw_data != 0
                        })
                    });
                if let Some(backed) = backing::ensure(out, current, number, end, initialized, image)? {
                    updated = Some(backed);
                }
            }
            if id == TLS {
                if end > barrier {
                    return Err(Decline::new(Kind::Capacity, "ordered TLS exceeds its contiguous owned extent"));
                }
                let (number, _) = headers.section_at(out.rva).ok_or("TLS output header is absent")?;
                let initialized = objects.iter().any(|(_, o)| {
                    o.sections.iter().enumerate().any(|(si, h)| {
                        group(o.section_name_at(si)) == Some(TLS)
                            && h.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                            && h.size_of_raw_data != 0
                    })
                });
                if let Some(backed) = backing::ensure(out, headers, number, end, initialized, image)? {
                    updated = Some(backed);
                }
                let header = &updated.as_ref().unwrap_or(headers).sections[number];
                let capacity = backing::virtual_capacity(headers, header);
                let capacity = if initialized { u64::from(header.raw_size).min(capacity) } else { capacity };
                if end > capacity || out.file_off != u64::from(header.raw_offset) {
                    return Err(Decline::new(Kind::Capacity, "ordered TLS exceeds its mapped output capacity"));
                }
                let virtual_size = headers.resized_in_place(out.size, end, pure && out.reserve.1 == 0);
                if virtual_size != out.size {
                    if virtual_size == 0 {
                        // Windows loads no image with an empty section.
                        return Err(Decline::from("the edit leaves nothing in .tls"));
                    }
                    out.size = virtual_size;
                    image.write(header.at + 8, &(virtual_size as u32).to_le_bytes())?;
                    let next = updated.get_or_insert_with(|| headers.clone());
                    next.sections[number].virtual_size = virtual_size as u32;
                }
            } else if end > old_end {
                let current_headers = updated.as_ref().unwrap_or(headers);
                if out.reserve.1 != 0 {
                    let at = out.cursor;
                    end = place(&mut table_rows, at);
                    let capacity = (end - at).saturating_add((end - at).max(32)).min(out.reserve.1.saturating_sub(at));
                    if end > out.reserve.1 {
                        // The next full link grows this reserve.
                        return Err(Decline::reserve_full(
                            &out.name,
                            format!(
                                "the reserve of {} is full (ordered callbacks need {:#x} bytes)",
                                String::from_utf8_lossy(&out.name),
                                end - at
                            ),
                        ));
                    }
                    out.cursor = at + capacity;
                    extent = Some(TableExtent::new(output, at, capacity).ok_or("invalid ordered extent")?);
                } else {
                    let (number, header) =
                        current_headers.section_at(out.rva).ok_or("callback output header is absent")?;
                    let at = out.size;
                    end = place(&mut table_rows, at);
                    let capacity = current_headers.backed_capacity(header);
                    if end > capacity || out.file_off != u64::from(header.raw_offset) {
                        return Err(Decline::new(
                            Kind::Capacity,
                            "ordered callbacks exceed their mapped output capacity",
                        ));
                    }
                    extent = Some(TableExtent::new(output, at, capacity - at).ok_or("invalid ordered extent")?);
                    out.size = end;
                    image.write(header.at + 8, &(end as u32).to_le_bytes())?;
                    let next = updated.get_or_insert_with(|| headers.clone());
                    next.sections[number].virtual_size = end as u32;
                }
            } else if id != TLS && old_end > start {
                extent = Some(TableExtent::new(output, start, old_end - start).ok_or("invalid ordered extent")?);
            }
            if id != TLS && end > out.size {
                let (number, header) = headers.section_at(out.rva).ok_or("ordered header is missing")?;
                out.size = end;
                image.write(header.at + 8, &(end as u32).to_le_bytes())?;
                let next = updated.get_or_insert_with(|| headers.clone());
                next.sections[number].virtual_size = end as u32;
            }
            if id == TLS {
                extents[0] = extent;
            } else if table == b".CRT" {
                extents[1] = extent;
            } else if let Some(extent) = extent {
                named_extents.insert(table, extent);
            }
            rows[id.index()].extend(table_rows);
        }
    }
    let groups = state.ordered.as_mut().unwrap();
    // Only owners whose source geometry changed need a metadata overlay.
    for shape in shapes {
        let old = groups.owner(shape.id).ok_or("ordered owner proof is unreadable")?;
        if old != Some(shape) {
            groups
                .note(shape, || {
                    std::array::from_fn(|id| rows[id].iter().filter(|r| r.owner == shape.id).cloned().collect())
                })
                .map_err(|_| "ordered owner proof is unreadable")?;
        }
    }
    groups.extents = extents;
    groups.named_extents = named_extents;
    groups.projected = OrderedGroup::ALL
        .into_iter()
        .zip(rows)
        .filter(|(id, _)| active.contains(*id))
        .flat_map(|(_, rows)| rows)
        .collect();
    moved::commit(par, state)?;
    Ok(updated)
}

/// Reflow owns each old and new group interval, including its alignment holes.
/// Clear these before any contributor is emitted so padding retains no old data.
pub fn clear(
    state: &State,
    headers: &bald_pe_incr_tables::headers::Headers,
    image: &mut bald_pe_incr_image::image::Image<'_>,
) -> Result<(), String> {
    let Some(groups) = &state.ordered else {
        return Ok(());
    };
    for id in OrderedGroup::ALL {
        if !groups.active.contains(id) {
            continue;
        }
        // A table whose entries all keep their places is not laid out
        // again; clearing it would also wipe what lies between its entries.
        let (before, after) = (placements(&groups.previous, id), placements(&groups.projected, id));
        let kept = |table: &[u8]| before.get(table).is_some_and(|rows| after.get(table) == Some(rows));
        for rows in [&groups.previous, &groups.projected] {
            let mut tables: std::collections::BTreeMap<(u32, &[u8]), (u64, u64)> = Default::default();
            let mut slots = Vec::new();
            for row in rows.iter().filter(|r| group(&r.name) == Some(id)) {
                if kept(namespace(&row.name)) {
                    // The patch writes its own objects' entries again.
                    if state.in_patch.contains(&(row.owner as usize)) {
                        slots.push((row.output, row.offset, row.offset + row.len));
                    }
                    continue;
                }
                let (start, end) = tables.entry((row.output, namespace(&row.name))).or_insert((row.offset, 0));
                *start = (*start).min(row.offset);
                *end = (*end).max(row.offset + row.len);
            }
            for (output, start, end) in
                tables.into_iter().map(|((output, _), (start, end))| (output, start, end)).chain(slots)
            {
                let out = &state.outputs[output as usize];
                let (_, header) = headers.section_at(out.rva).ok_or("ordered output header is missing")?;
                let end = end.min(u64::from(header.raw_size));
                if header.raw_offset != 0 && start < end {
                    image.fill((out.file_off + start) as usize, (end - start) as usize, 0)?;
                }
            }
        }
    }
    Ok(())
}

type Placements<'a> = std::collections::BTreeMap<&'a [u8], Vec<(u32, u32, u32, u64, u64)>>;

/// Each of a group's tables' entries, by owner and section, with their places.
fn placements(rows: &[Row], id: OrderedGroup) -> Placements<'_> {
    let mut tables = Placements::new();
    for row in rows.iter().filter(|r| group(&r.name) == Some(id)) {
        tables.entry(namespace(&row.name)).or_default().push((row.owner, row.ordinal, row.output, row.offset, row.len));
    }
    tables.values_mut().for_each(|rows| rows.sort_unstable());
    tables
}

/// CRT tables whose walkers skip null entries: initializers and
/// terminators, not the loader's TLS callbacks.
fn null_skipping(name: &[u8]) -> bool {
    bald_coff_types::section_family::is_crt_table(name) && !name.starts_with(b".CRT$XL")
}

/// Whether bytes no entry of a table owns lie between its entries: a gap
/// wider than the next entry's alignment needs.
fn interleaved(rows: &[&Row], state: &State) -> bool {
    let mut laid: Vec<&Row> = rows.to_vec();
    laid.sort_unstable_by_key(|row| (row.offset, row.len));
    laid.windows(2).any(|pair| {
        let rva = state.outputs.get(pair[1].output as usize).map_or(0, |out| out.rva);
        let end = pair[0].offset + pair[0].len;
        let aligned = (rva + end).next_multiple_of(u64::from(pair[1].alignment.max(1))) - rva;
        pair[1].output == pair[0].output && pair[1].offset > aligned
    })
}

/// Each owner's place in the current selection order, when a patch admitted
/// one that differs from the recorded objects' order: rustc repartitioned an
/// rlib's codegen units, or selected them in another order. A full link
/// orders a table's entries of one name by object, which is that order.
/// `None` when the order is the objects' own (the recorded one).
fn selection_rank(state: &State) -> Option<FxHashMap<u32, u32>> {
    let owners = state.roots.as_ref()?.selection_order.as_ref()?.owners.as_ref()?;
    if owners.windows(2).all(|pair| pair[0] < pair[1]) {
        return None;
    }
    Some(owners.iter().enumerate().map(|(at, &owner)| (owner, at as u32)).collect())
}
