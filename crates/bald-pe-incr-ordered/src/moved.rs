//! Unchanged contributors' rows a callbacks reflow keeps out of the patch
//! (O3DE's 750 objects: a new initializer in one shifts a CRT table, and
//! every C++ object has RTTI rows in the same group). Their bytes are
//! copied where the projection puts them, with their base relocations.
//! That holds for any row that stays put, and for a CRT table entry, a
//! pointer, wherever it goes. A row of another table that moves, or a name
//! in a row that moves, needs its objects: those are replayed first, as a
//! moved definition's users are.
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::{FIXED_RUN, Resolved};
use bald_pe_incr_ordered_state::{CALLBACKS, Move, NewOffset, OldOffset, Row, TLS, group, namespace, private_use_key};
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::{DIRECTORY_BASERELOC, Headers};
use bald_relink_reason::Decline;
use rustc_hash::FxHashMap;

/// After projection: where each kept-out row went, and the records that
/// say so. Names in a row move with it; its owner's slot (a placed
/// object's) or runs (a cold object's, which within a table's extent are
/// its rows alone) follow, and the ordered proof keeps its rows for the
/// next patch. Or, when it cannot copy them so, the objects to replay
/// first (`Groups::fallback`).
pub(crate) fn commit(par: &bald_par::Par, state: &mut State) -> Result<(), Decline> {
    let Some(groups) = state.ordered.as_ref().filter(|g| !g.moved.is_empty()) else {
        return Ok(());
    };
    let moved = groups.moved.clone();
    let is_moved = |row: &&Row| moved.contains(row.owner);
    let mut moves = Vec::new();
    let mut rows: Vec<(Row, Row)> = Vec::new();
    // Hundreds of thousands of rows in a large link: found by hash.
    let projected: FxHashMap<(u32, u32), &Row> =
        groups.projected.iter().map(|row| ((row.owner, row.ordinal), row)).collect();
    for old in groups.previous.iter().filter(is_moved).filter(|row| group(&row.name) == Some(CALLBACKS)) {
        let new = *projected.get(&(old.owner, old.ordinal)).ok_or("a kept-out table row has no projected place")?;
        if new.output != old.output {
            return Err("a kept-out table row changed output section".into());
        }
        // Every row, moved or not: the reflow clears the group's extent.
        moves.push(Move {
            owner: old.owner,
            output: old.output,
            old: OldOffset(old.offset),
            new: NewOffset(new.offset),
            len: old.len,
        });
        rows.push((old.clone(), new.clone()));
    }
    let base = |row: &Row| state.outputs[row.output as usize].rva + row.offset;
    let mut moving: Vec<(u64, u64, u32)> = rows
        .iter()
        .filter(|(old, new)| old.offset != new.offset && old.len != 0)
        .map(|(old, _)| (base(old), base(old) + old.len, old.owner))
        .collect();
    moving.sort_unstable();
    let fallback = |state: &mut State, owners: Vec<u32>| -> Result<(), Decline> {
        let groups = state.ordered.as_mut().unwrap();
        groups.fallback = owners;
        Err("kept-out table rows need their objects".into())
    };
    // Only a CRT table entry is the same bytes wherever it lies.
    if rows
        .iter()
        .any(|(old, new)| old.offset != new.offset && !bald_coff_types::section_family::is_crt_table(&old.name))
    {
        return fallback(state, moved.ids().to_vec());
    }
    let ranges: Vec<(u64, u64)> = moving.iter().map(|&(start, end, _)| (start, end)).collect();
    let rva_of = |key: u128| match state.resolve_key(key) {
        Some(Resolved::Defined { rva, .. }) => Some(rva),
        _ => None,
    };
    // Each name in a row that moves, with the row's owner.
    let mut names: Vec<(u128, u32)> = bald_pe_incr_live_users::defined_in(par, state, &ranges, rva_of)
        .into_iter()
        .map(|(key, rva)| (key, moving[moving.partition_point(|m| m.0 <= rva) - 1].2))
        .collect();
    let mut users = Vec::new();
    for (old, _) in rows.iter().filter(|(old, new)| old.offset != new.offset) {
        if old.definitions.iter().any(|&(key, _)| key == private_use_key(old.owner)) {
            users.push(old.owner);
        }
        // An empty row, such as a table's end marker, covers no address.
        if old.len == 0 {
            let here = |&(key, value): &(u128, u32)| rva_of(key) == Some(base(old) + u64::from(value));
            names.extend(old.definitions.iter().filter(|row| here(row)).map(|&(key, _)| (key, old.owner)));
        }
    }
    for (key, owner) in names {
        // Its definer's own uses of it no record lists.
        users.push(owner);
        let Some(found) = bald_pe_incr_live_users::users(state, key) else {
            return fallback(state, moved.ids().to_vec());
        };
        if found.rooted && !state.root_covered(key) {
            return fallback(state, moved.ids().to_vec());
        }
        users.extend(found.objects.into_iter().filter(|&oi| !state.in_patch.contains(&(oi as usize))));
    }
    if !users.is_empty() {
        users.sort_unstable();
        users.dedup();
        return fallback(state, users);
    }
    // No name moves with a row; the records follow. A cold owner's runs
    // are cut to the tables' extents, old and new, and its rows added.
    let mut extents: Vec<(u32, u64, u64)> = Vec::new();
    for rows in [&groups.previous, &groups.projected] {
        let mut tables: std::collections::BTreeMap<(u32, &[u8]), (u64, u64)> = Default::default();
        for row in rows.iter().filter(|row| group(&row.name) == Some(CALLBACKS)) {
            let entry = tables.entry((row.output, namespace(&row.name))).or_insert((u64::MAX, 0));
            *entry = (entry.0.min(row.offset), entry.1.max(row.offset + row.len));
        }
        extents.extend(tables.into_iter().map(|((output, _), (start, end))| (output, start, end)));
    }
    let proof_rows = |owner: u32| -> Result<Vec<Row>, Decline> {
        match groups.updates.get(&owner) {
            Some(update) => Ok(update.rows[TLS.index()].clone()),
            None => groups.proof.owner_rows(owner, TLS).ok_or_else(|| "ordered owner proof is unreadable".into()),
        }
    };
    let mut by_owner: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    for (at, (old, _)) in rows.iter().enumerate() {
        by_owner.entry(old.owner).or_default().push(at);
    }
    let mut updates = Vec::new();
    for &owner in moved.ids() {
        let shape = groups.owner(owner).ok_or("ordered owner proof is unreadable")?;
        let callbacks: Vec<Row> = by_owner.get(&owner).into_iter().flatten().map(|&at| rows[at].1.clone()).collect();
        updates.push((owner, shape, [proof_rows(owner)?, callbacks]));
    }
    for (&owner, moved) in &by_owner {
        let Some(detail) = &mut state.objects[owner as usize].detail else { continue };
        // By key, for an object of thousands of both: the last row for one counts, in the first section of it.
        let mut offsets: FxHashMap<&[u8], u64> =
            moved.iter().map(|&at| (rows[at].0.key.as_slice(), rows[at].1.offset)).collect();
        for slot in &mut detail.sections {
            slot.off = offsets.remove(slot.key.as_slice()).unwrap_or(slot.off);
        }
    }
    for &owner in moved.ids() {
        let object = &mut state.objects[owner as usize];
        if object.detail.is_some() {
            continue;
        }
        let mut runs = Vec::new();
        for &(out, off, len) in &object.ranges {
            let index = out & !FIXED_RUN;
            // What lies outside the tables' extents stays.
            let mut pieces = vec![(off, off + len)];
            for &(_, start, end) in extents.iter().filter(|e| e.0 == index) {
                pieces = pieces
                    .into_iter()
                    .flat_map(|(a, b)| [(a, b.min(start)), (a.max(end), b)])
                    .filter(|(a, b)| a < b)
                    .collect();
            }
            runs.extend(pieces.into_iter().map(|(a, b)| (out, a, b - a)));
        }
        for (old, new) in by_owner.get(&owner).into_iter().flatten().map(|&at| &rows[at]).filter(|r| r.1.len != 0) {
            let fixed = if bald_pe_incr_refs::policy::fixed_position(&old.name) { FIXED_RUN } else { 0 };
            runs.push((new.output | fixed, new.offset, new.len));
        }
        object.ranges = runs;
    }
    state.owners = Default::default();
    let groups = state.ordered.as_mut().unwrap();
    for (owner, shape, owner_rows) in updates {
        if let Some(shape) = shape {
            groups.updates.insert(owner, bald_pe_incr_ordered_state::OwnerUpdate { owner: shape, rows: owner_rows });
        }
    }
    groups.moves = moves;
    Ok(())
}

/// The objects to replay before a patch that could not keep them out
/// (`commit`'s fallback), if that is why it declined.
pub fn fallback(state: &State) -> Option<Vec<bald_pe_incr_live_users::source::Input>> {
    let owners = &state.ordered.as_ref()?.fallback;
    if owners.is_empty() {
        return None;
    }
    owners.iter().map(|&oi| bald_pe_incr_live_users::source::Input::recorded(state, oi)).collect()
}

/// A moved row: its old RVA, new RVA, bytes and base relocation sites.
struct Entry {
    old_rva: u64,
    new_rva: u64,
    bytes: Vec<u8>,
    sites: Vec<(u64, u16)>,
}

/// The moved rows, read before the reflow clears the group.
pub struct Moved(Vec<Entry>);

impl Moved {
    pub fn read(state: &State, headers: &Headers, image: &Image<'_>) -> Result<Self, String> {
        let Some(groups) = state.ordered.as_ref().filter(|g| !g.moves.is_empty()) else {
            return Ok(Self(Vec::new()));
        };
        let sites = match headers.directory::<DIRECTORY_BASERELOC>(image.base()) {
            Some((rva, size)) if size != 0 => {
                let section = headers.sections.iter().find(|s| s.rva == rva).ok_or("unreadable base relocations")?;
                let table =
                    image.read(section.raw_offset as usize, size as usize).ok_or("unreadable base relocations")?;
                bald_pe_incr_tables::tables::parse_relocs(&table).ok_or("malformed base relocations")?
            }
            _ => Vec::new(),
        };
        let mut moved = Vec::new();
        for m in groups.moves.iter().filter(|m| m.len != 0) {
            let base = state.outputs[m.output as usize].rva;
            let (old, new) = (base + m.old.0, base + m.new.0);
            let at = state.file_offset(old, m.len).ok_or("a moved table entry has no file bytes")?;
            let bytes = image.read(at, m.len as usize).ok_or("a moved table entry is outside the image")?.into_owned();
            let from = sites.partition_point(|s| s.0 < old);
            let own =
                sites[from..].iter().take_while(|s| s.0 < old + m.len).map(|&(rva, kind)| (rva - old + new, kind));
            moved.push(Entry { old_rva: old, new_rva: new, bytes, sites: own.collect() });
        }
        Ok(Self(moved))
    }

    /// Their old and new ranges, whose base relocations the patch replaces.
    pub fn ranges(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.0.iter().flat_map(|entry| {
            let len = entry.bytes.len() as u64;
            [entry.old_rva, entry.new_rva].map(|at| (at, at + len))
        })
    }

    /// Whether any row moved (the rest are written back where they were).
    pub fn any(&self) -> bool {
        self.0.iter().any(|entry| entry.old_rva != entry.new_rva)
    }

    /// Write each row at its new place, after the patch's objects: their
    /// base relocations go to `bases`.
    pub fn write(self, state: &State, image: &mut Image<'_>, bases: &mut Vec<(u64, u16)>) -> Result<(), String> {
        for Entry { new_rva: new, bytes, sites, .. } in &self.0 {
            let at = state.file_offset(*new, bytes.len() as u64).ok_or("a moved table entry has no file bytes")?;
            image.write(at, bytes)?;
            bases.extend(sites.iter().copied());
        }
        Ok(())
    }
}
