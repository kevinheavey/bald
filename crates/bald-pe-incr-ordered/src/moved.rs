//! Unchanged contributors' CRT table entries a reflow moves instead of
//! replaying their objects (O3DE's 750, a new initializer in one of them
//! shifting the rest). A `.CRT$X*` entry is a pointer: its bytes and base
//! relocations are the same wherever it lies. What the move changes is
//! where its owner's records, and any name in it (the table's end marker),
//! say it is.
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::{FIXED_RUN, Resolved};
use bald_pe_incr_ordered_state::{CALLBACKS, Move, Row, TLS};
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::{DIRECTORY_BASERELOC, Headers};

/// Whether `missing`, unchanged owners of a reflowed callbacks group, can
/// stay out of the patch: they contribute only CRT table entries to it.
pub(crate) fn movable(active: u8, previous: &[Row], missing: &[u32]) -> bool {
    active == 1 << CALLBACKS
        && previous
            .iter()
            .filter(|row| missing.binary_search(&row.owner).is_ok())
            .all(|row| bald_coff_types::section_family::is_crt_table(&row.name))
}

fn ranges<'r>(state: &State, rows: impl Iterator<Item = &'r Row>) -> Vec<(u64, u64)> {
    let mut ranges: Vec<_> = rows
        .filter(|row| row.len != 0)
        .map(|row| {
            let start = state.outputs[row.output as usize].rva + row.offset;
            (start, start + row.len)
        })
        .collect();
    ranges.sort_unstable();
    ranges
}

/// The names the image defines in `ranges` (sorted, disjoint RVA ranges),
/// with their bindings: the full link's and those patches added.
fn names_in(state: &State, ranges: &[(u64, u64)]) -> Vec<(u128, u64, u32)> {
    use rayon::prelude::*;
    let inside = |rva: u64| {
        let at = ranges.partition_point(|range| range.0 <= rva);
        at.checked_sub(1).is_some_and(|at| rva < ranges[at].1)
    };
    let found = |key: u128| match state.resolve_key(key) {
        Some(Resolved::Defined { rva, out }) if inside(rva) => Some((key, rva, out)),
        _ => None,
    };
    let mut names: Vec<_> =
        (0..state.names.len()).into_par_iter().filter_map(|at| found(state.names.at(at).0)).collect();
    names.extend(
        state.added.to_vec().iter().filter(|b| state.names.search(b.key).is_err()).filter_map(|b| found(b.key)),
    );
    names
}

/// The objects outside the patch that use a name in a moved owner's rows
/// (a CRT's end marker), and its owner, whose own uses of it no record
/// lists: replayed first, as a moved definition's users are. None when a
/// user cannot be told.
pub(crate) fn users(state: &State, previous: &[Row], moved: &[u32]) -> Option<Vec<u32>> {
    let rows: Vec<&Row> = previous.iter().filter(|row| moved.binary_search(&row.owner).is_ok()).collect();
    let ranges = ranges(state, rows.iter().copied());
    let mut users = Vec::new();
    for (key, rva, _) in names_in(state, &ranges) {
        let start = |row: &&Row| state.outputs[row.output as usize].rva + row.offset;
        users.extend(rows.iter().filter(|row| (start(row)..start(row) + row.len).contains(&rva)).map(|row| row.owner));
        let found = bald_pe_incr_live_users::users(state, key)?;
        if found.rooted && !state.root_covered(key) {
            return None;
        }
        users.extend(found.objects.into_iter().filter(|&oi| !state.in_patch.contains(&(oi as usize))));
    }
    users.sort_unstable();
    users.dedup();
    Some(users)
}

/// After projection: where each moved row went, and the records that say
/// so. Names in a row move with it; its owner's slot (a placed object's) or
/// runs (a cold object's, which in a table's extent are its rows alone)
/// follow, and the ordered proof keeps its rows for the next patch.
pub(crate) fn commit(state: &mut State) -> Result<(), String> {
    let Some(groups) = state.ordered.as_ref().filter(|g| !g.moved.is_empty()) else {
        return Ok(());
    };
    let moved = groups.moved.clone();
    let is_moved = |row: &&Row| moved.binary_search(&row.owner).is_ok();
    let mut moves = Vec::new();
    let mut rows: Vec<(u32, Row, Row)> = Vec::new();
    for old in groups.previous.iter().filter(is_moved) {
        let new = groups
            .projected
            .iter()
            .find(|row| row.owner == old.owner && row.ordinal == old.ordinal)
            .ok_or("a moved table entry has no projected place")?;
        if new.output != old.output {
            return Err("a moved table entry changed output section".into());
        }
        // Every row, moved or not: the reflow clears the group's extent.
        moves.push(Move { owner: old.owner, output: old.output, old: old.offset, new: new.offset, len: old.len });
        rows.push((old.owner, old.clone(), new.clone()));
    }
    // The extents the group's rows had and have: a cold owner's runs there
    // are rows (and their padding) only.
    let extent = |rows: &mut dyn Iterator<Item = &Row>| {
        rows.filter(|row| bald_pe_incr_ordered_state::group(&row.name) == Some(CALLBACKS))
            .map(|row| (row.output, row.offset, row.offset + row.len))
            .collect::<Vec<_>>()
    };
    let mut extents = extent(&mut groups.previous.iter());
    extents.extend(extent(&mut groups.projected.iter()));
    let ranges_old = ranges(state, groups.previous.iter().filter(is_moved));
    let names = names_in(state, &ranges_old);
    let shifted = |rva: u64| {
        moves.iter().find_map(|m| {
            let base = state.outputs[m.output as usize].rva;
            (base + m.old..base + m.old + m.len.max(1)).contains(&rva).then(|| rva - m.old + m.new)
        })
    };
    let names: Vec<_> = names.into_iter().filter_map(|(key, rva, out)| Some((key, shifted(rva)?, out))).collect();
    let names: Vec<_> = names
        .into_iter()
        .filter(|&(key, rva, out)| state.resolve_key(key) != Some(Resolved::Defined { rva, out }))
        .collect();
    let rebound: Vec<(u128, Resolved, bool)> = names
        .iter()
        .map(|&(key, rva, out)| {
            (key, Resolved::Defined { rva, out }, state.added.get(key).is_some_and(|b| b.is_weak()))
        })
        .collect();
    let pins: Vec<(u128, u64)> = names.iter().map(|&(key, rva, _)| (key, rva)).collect();
    let proof_rows = |owner: u32| -> Result<Vec<Row>, String> {
        match groups.changed_rows.get(&owner) {
            Some(rows) => Ok(rows[TLS].clone()),
            None => groups.proof.owner_rows(owner, TLS).ok_or_else(|| "ordered owner proof is unreadable".into()),
        }
    };
    let mut updates = Vec::new();
    for &owner in &moved {
        let shape = groups.owner(owner).ok_or("ordered owner proof is unreadable")?;
        let callbacks: Vec<Row> = rows.iter().filter(|r| r.0 == owner).map(|r| r.2.clone()).collect();
        updates.push((owner, shape, [proof_rows(owner)?, callbacks]));
    }
    for (key, resolved, weak) in rebound {
        if weak { state.add_weak(key, resolved) } else { state.add(key, resolved) }
    }
    for (owner, old, new) in &rows {
        let object = &mut state.objects[*owner as usize];
        if let Some(detail) = &mut object.detail {
            if let Some(slot) = detail.sections.iter_mut().find(|s| s.key == old.key) {
                slot.off = new.offset;
            }
            for pin in &mut detail.pinned {
                if let Some(&(_, rva)) = pins.iter().find(|p| p.0 == pin.key) {
                    pin.rva = rva;
                }
            }
        } else {
            let mut runs = Vec::new();
            for &(out, off, len) in &object.ranges {
                let index = out & !FIXED_RUN;
                // What lies outside the group's old and new extents stays.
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
            object.ranges = runs;
        }
    }
    for (owner, old, new) in rows {
        let object = &mut state.objects[owner as usize];
        if object.detail.is_none() && new.len != 0 {
            let fixed = if bald_pe_incr_refs::policy::fixed_position(&old.name) { FIXED_RUN } else { 0 };
            object.ranges.push((new.output | fixed, new.offset, new.len));
        }
    }
    state.owners = Default::default();
    let groups = state.ordered.as_mut().unwrap();
    for (owner, shape, owner_rows) in updates {
        if let Some(shape) = shape {
            groups.updates.entry(owner).or_insert(shape);
            groups.changed_rows.insert(owner, owner_rows);
        }
    }
    groups.moves = moves;
    Ok(())
}

/// A moved row: its old RVA, new RVA, bytes and base relocation sites.
type Entry = (u64, u64, Vec<u8>, Vec<(u64, u16)>);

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
        for m in &groups.moves {
            let base = state.outputs[m.output as usize].rva;
            let (old, new) = (base + m.old, base + m.new);
            let at = state.file_offset(old, m.len).ok_or("a moved table entry has no file bytes")?;
            let bytes = image.read(at, m.len as usize).ok_or("a moved table entry is outside the image")?.into_owned();
            let from = sites.partition_point(|s| s.0 < old);
            let own =
                sites[from..].iter().take_while(|s| s.0 < old + m.len).map(|&(rva, kind)| (rva - old + new, kind));
            moved.push((old, new, bytes, own.collect()));
        }
        Ok(Self(moved))
    }

    /// Their old and new ranges, whose base relocations the patch replaces.
    pub fn ranges(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.0.iter().flat_map(|(old, new, bytes, _)| {
            let len = bytes.len() as u64;
            [(*old, old + len), (*new, new + len)]
        })
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Write each row at its new place, after the patch's objects: their
    /// base relocations go to `bases`.
    pub fn write(&self, state: &State, image: &mut Image<'_>, bases: &mut Vec<(u64, u16)>) -> Result<(), String> {
        for (_, new, bytes, sites) in &self.0 {
            let at = state.file_offset(*new, bytes.len() as u64).ok_or("a moved table entry has no file bytes")?;
            image.write(at, bytes)?;
            bases.extend(sites.iter().copied());
        }
        Ok(())
    }
}
