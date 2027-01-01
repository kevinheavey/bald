//! The unwind records of a re-placed image: `.eh_frame` and its search
//! table, in the room the full link left after each, or where a first
//! patch moves them where it left none.
//!
//! A large image has most of a million records in tens of megabytes. A
//! patch touches what it changes: it empties the records of the code it
//! replaces, which the search table finds, appends those of the code it
//! lays out, and merges both into the table. The records it leaves are
//! not read, unless a first patch has to move them all.
use bald_elf_replace_eh::{
    Selected, append_header_entries, empty, fde_at, header, initial_location, moved, parse, ranges,
};
use bald_elf_replace_elf::{Rela, Writes, span};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan, replaced};
use bald_elf_replace_reloc::Context;
use bald_elf_replace_state::State;
use bald_failure::Failure;

/// The four bytes a search table of this crate starts with: version 1, a
/// PC-relative pointer to the records, a count, and entries relative to the
/// table.
const TABLE: [u8; 4] = [1, 0x1b, 0x03, 0x3b];

/// The records `selected` of an object laid out by `laid`, relocated to
/// load at `base`.
fn relocated(
    image: &Image<'_>,
    laid: &bald_elf_replace_plan::Laid,
    selected: &Selected,
    base: u64,
) -> Result<Vec<u8>, String> {
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let context = Context { pie: image.pie, shared: false, relax: false, lld: false, thread_pointer: None };
    let mut bytes = selected.bytes.clone();
    let target_of = |rela: &Rela| {
        let target = laid.targets.get(rela.sym as usize).copied().flatten();
        target.ok_or_else(|| "an unwind record's symbol was not resolved".to_owned())
    };
    let with_target = |rela: &Rela| Ok(((rela.kind, rela.offset, rela.addend), target_of(rela)?));
    let paired = machine.paired(base, &mut selected.relocations.iter().map(with_target), &context)?;
    for rela in &selected.relocations {
        let target = target_of(rela)?;
        let fields = (rela.kind, rela.offset, rela.addend);
        if machine.apply(&mut bytes, base, false, fields, &target, &context, &paired)?.is_some() {
            return Err("an unwind record would need a dynamic relocation".into());
        }
    }
    Ok(bytes)
}

/// Rewrite the records and the table for the patch `plan` makes of
/// `objects`. Returns their sizes. Ranges may overlap as `lld` alone.
#[allow(clippy::too_many_arguments)]
pub fn rewrite(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &mut State,
    first: bool,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    lld: bool,
    writes: &mut Writes,
) -> Result<(u64, u64), String> {
    // The full link's own records and table, where it left room after
    // them, are as good as ones a patch moved.
    let here = image.elf.find(b".eh_frame").is_some_and(|i| image.elf.sections[i].addr == state.eh_frame.vaddr());
    let table = span(image.elf.data, state.eh_frame_hdr.offset(), state.eh_frame_hdr.used());
    let Some(table) = table.filter(|table| (!first || here) && table.starts_with(&TABLE)) else {
        return rebuild(par, image, state, first, objects, plan, lld, writes);
    };
    // A debug build makes both and compares them.
    let whole = cfg!(debug_assertions).then(|| {
        let (mut state, mut writes) = (state.clone(), Writes::default());
        rebuild(par, image, &mut state, first, objects, plan, lld, &mut writes).map(|sizes| (sizes, state, writes))
    });
    let made = writes.bytes.len();
    let sizes = update(image, state, objects, plan, lld, table, writes)?;
    if let Some(whole) = whole {
        let (all, rebuilt, other) = whole?;
        let regions = [(state.eh_frame.offset(), sizes.0), (state.eh_frame_hdr.offset(), sizes.1)];
        let regions = regions.into_iter().chain(original(image).map(|section| (section.offset, section.size)));
        for (offset, size) in regions {
            let written = |puts: &[(u64, Vec<u8>)]| {
                let mut bytes = span(image.elf.data, offset, size).map(<[u8]>::to_vec).unwrap_or_else(|| {
                    let held = (image.elf.data.len() as u64).saturating_sub(offset).min(size);
                    let mut bytes = span(image.elf.data, offset, held).unwrap_or_default().to_vec();
                    bytes.resize(size as usize, 0);
                    bytes
                });
                for (at, put) in puts.iter().filter(|(at, _)| (offset..offset + size).contains(at)) {
                    let start = (at - offset) as usize;
                    let end = (start + put.len()).min(bytes.len());
                    bytes[start..end].copy_from_slice(&put[..end - start]);
                }
                bytes
            };
            assert!(written(&writes.bytes[made..]) == written(&other.bytes), "unwind records at {offset:#x} differ");
        }
        assert_eq!(
            (all, rebuilt.eh_frame.used(), rebuilt.eh_frame_hdr.used()),
            (sizes, state.eh_frame.used(), state.eh_frame_hdr.used())
        );
    }
    Ok(sizes)
}

/// The image's original copy of the records, which crtbegin may still
/// register: its section, kept for strip and objcopy.
fn original(image: &Image<'_>) -> Option<bald_elf_replace_elf::Section> {
    let index = image.elf.find(b".bald.eh_frame.orig").or_else(|| image.elf.find(b".eh_frame"))?;
    Some(image.elf.sections[index])
}

/// Every record read, emptied or kept, and the table built of them all.
#[allow(clippy::too_many_arguments)]
fn rebuild(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &mut State,
    first: bool,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    lld: bool,
    writes: &mut Writes,
) -> Result<(u64, u64), String> {
    let code = replaced::<true>(objects);
    let old_code = |address: u64| code.contains(address);
    // A first patch reads the image's records once: they are the original
    // copy, and the moved one has each record where they have it.
    let own = match image.elf.find(b".eh_frame").filter(|_| first) {
        Some(index) => {
            let bytes = image.elf.bytes(index).ok_or("the image's .eh_frame is malformed")?;
            Some((image.elf.sections[index], parse(bytes)?))
        }
        None => None,
    };
    let read;
    // Empty stale ranges in the original copy too.
    if let Some(section) = original(image) {
        let bytes = span(image.elf.data, section.offset, section.size).ok_or("the original .eh_frame is malformed")?;
        let frames = match &own {
            Some((own, frames)) if own.offset == section.offset && own.size == section.size => frames,
            _ => {
                read = parse(bytes)?;
                &read
            }
        };
        for fde in frames.fdes() {
            let begin = initial_location(bytes, fde, section.addr).ok_or("an original FDE is malformed")?;
            if old_code(begin) {
                let mut record = bytes[fde.start..fde.end].to_vec();
                let within = bald_elf_replace_eh::Fde { range: fde.range - fde.start, ..*fde };
                empty(&mut record, &within).map_err(|_| "an original FDE is malformed")?;
                writes.put(section.offset + fde.start as u64, record);
            }
        }
    }
    // The records as they are, moved where they can grow on a first patch.
    let mut records = if first {
        let (section, frames) = own.as_ref().ok_or("the image has no .eh_frame")?;
        let mut moved =
            moved(frames, section.addr, state.eh_frame.vaddr()).ok_or("the image's .eh_frame cannot move")?;
        moved.truncate(frames.end());
        moved
    } else {
        let records = span(image.elf.data, state.eh_frame.offset(), state.eh_frame.used());
        records.ok_or("the moved .eh_frame is gone")?.to_vec()
    };
    // Movement adjusts fields without changing record positions. Consume the
    // parsed view before zeroing any ranges, retaining only the row offsets.
    let fdes = match own {
        Some((_, frames)) => frames.into_fdes(),
        None => parse(&records)?.into_fdes(),
    };
    for fde in &fdes {
        let begin = initial_location(&records, fde, state.eh_frame.vaddr()).ok_or("an FDE is malformed")?;
        if old_code(begin) {
            empty(&mut records, fde).map_err(|_| "an FDE is malformed")?;
        }
    }
    let kept = records.len();
    for laid in &plan.objects {
        if let Some(selected) = laid.selected_frames() {
            let base = state.eh_frame.vaddr().checked_add(records.len() as u64).ok_or("the FDE address overflows")?;
            records.extend_from_slice(&relocated(image, laid, selected, base)?);
        }
    }
    let moved = state
        .eh_frame
        .with_used(0)
        .and_then(|area| area.finish_eh_frame(&mut records))
        .ok_or("the moved .eh_frame is full")?;
    let frames = parse(&records)?;
    let header = header(par, &frames, state.eh_frame.vaddr(), state.eh_frame_hdr.vaddr())
        .ok_or("the .eh_frame_hdr table cannot be built")?;
    if !lld {
        let new = ranges::functions(&frames, kept, state.eh_frame.vaddr()).ok_or("an FDE is malformed")?;
        apart(&header, state.eh_frame_hdr.vaddr(), new)?;
    }
    state.eh_frame_hdr = state.eh_frame_hdr.with_used(header.len() as u64).ok_or("the moved .eh_frame_hdr is full")?;
    state.eh_frame = moved;
    let sizes = (records.len() as u64, header.len() as u64);
    writes.put(state.eh_frame.offset(), records);
    writes.put(state.eh_frame_hdr.offset(), header);
    Ok(sizes)
}

/// The records and `table`, which an earlier patch built, changed where
/// this patch changes them.
fn update(
    image: &Image<'_>,
    state: &mut State,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    lld: bool,
    table: &[u8],
    writes: &mut Writes,
) -> Result<(u64, u64), String> {
    let malformed = || "the moved .eh_frame_hdr is malformed".to_owned();
    let (frame, at) = (state.eh_frame, state.eh_frame_hdr.vaddr());
    let records = span(image.elf.data, frame.offset(), frame.used()).ok_or("the moved .eh_frame is gone")?;
    let (entries, rest) = table.get(12..).ok_or_else(malformed)?.as_chunks::<8>();
    if !rest.is_empty() || table[8..12] != (entries.len() as u32).to_le_bytes() {
        return Err(malformed());
    }
    // The table is in the order of the functions: those of each range of
    // code the patch replaces are together.
    let mut gone = Vec::new();
    let original = original(image);
    for &(start, size, _) in objects.iter().flat_map(|(_, old)| old.replaced()).filter(|range| range.2) {
        for index in retired_rows(entries, at, start, size) {
            let record = entry_address::<4>(&entries[index], at);
            let within = usize::try_from(record.wrapping_sub(frame.vaddr())).map_err(|_| malformed())?;
            let fde = fde_at(records, within).ok_or("an FDE is malformed")?;
            // A record with its address range emptied, as `bytes` have it.
            let emptied = |bytes: &[u8]| {
                let mut record = bytes.get(fde.start..fde.end)?.to_vec();
                empty(&mut record, &bald_elf_replace_eh::Fde { range: fde.range - fde.start, ..fde }).ok()?;
                Some(record)
            };
            // The original copy holds the image's own records where the
            // moved ones are: one starts as its moved copy does.
            let copy =
                original.and_then(|section| Some((section, span(image.elf.data, section.offset, section.size)?)));
            let same = |bytes: &&[u8]| bytes.get(fde.start..fde.start + 8) == records.get(fde.start..fde.start + 8);
            if let Some((section, bytes)) = copy.filter(|(_, bytes)| same(bytes)) {
                writes.put(section.offset + fde.start as u64, emptied(bytes).ok_or("an original FDE is malformed")?);
            }
            writes.put(frame.offset() + fde.start as u64, emptied(records).ok_or("an FDE is malformed")?);
            gone.push(index);
        }
    }
    let remaining = Remaining::after_retirement(entries, &mut gone);
    // The records of what the patch lays out follow the others.
    let (mut tail, mut added, mut new) = (Vec::new(), Vec::new(), Vec::new());
    for laid in &plan.objects {
        if let Some(selected) = laid.selected_frames() {
            let base = (frame.vaddr() + frame.used()).checked_add(tail.len() as u64).ok_or_else(malformed)?;
            let bytes = relocated(image, laid, selected, base)?;
            let frames = parse(&bytes)?;
            append_header_entries(&frames, base, &mut added).map_err(|_| "an FDE is malformed")?;
            if !lld {
                new.extend(ranges::functions(&frames, 0, base).ok_or("an FDE is malformed")?);
            }
            tail.extend_from_slice(&bytes);
        }
    }
    let moved = frame.finish_eh_frame(&mut tail).ok_or("the moved .eh_frame is full")?;
    added.sort_unstable();
    let count = remaining.len() + added.len();
    let mut built = Vec::with_capacity(12 + count * 8);
    merge_table(&table[..8], remaining, &added, at, &mut built).map_err(|_| malformed())?;
    apart(&built, at, new)?;
    state.eh_frame_hdr = state.eh_frame_hdr.with_used(built.len() as u64).ok_or("the moved .eh_frame_hdr is full")?;
    let sizes = (frame.used() + tail.len() as u64, built.len() as u64);
    writes.put(frame.offset() + frame.used(), tail);
    state.eh_frame = moved;
    // Written from the first entry that differs.
    let same = built.iter().zip(table).skip(12).take_while(|(new, old)| new == old).count() / 8 * 8;
    writes.put(state.eh_frame_hdr.offset(), built[..12].to_vec());
    writes.put(state.eh_frame_hdr.offset() + 12 + same as u64, built[12 + same..].to_vec());
    Ok(sizes)
}

/// GNU ld refuses a function that reaches into the next one.
fn apart(table: &[u8], at: u64, new: Vec<(u64, u64)>) -> Result<(), String> {
    let fit = ranges::apart(table, at, new.into_iter());
    fit.then_some(()).ok_or_else(|| "the ranges of unwind records overlap".into())
}

fn entry_address<const FIELD: usize>(entry: &[u8; 8], base: u64) -> u64 {
    let relative = i32::from_le_bytes([entry[FIELD], entry[FIELD + 1], entry[FIELD + 2], entry[FIELD + 3]]);
    base.wrapping_add_signed(i64::from(relative))
}

/// The search table is sorted by function PC. Its matching FDEs form
/// one run, even when several records start at the same address.
fn retired_rows(entries: &[[u8; 8]], at: u64, start: u64, size: u64) -> std::ops::Range<usize> {
    let first = entries.partition_point(|entry| entry_address::<0>(entry, at) < start);
    let mut last = first;
    while last < entries.len() && entry_address::<0>(&entries[last], at).wrapping_sub(start) < size {
        last += 1;
    }
    first..last
}

/// Retirements can overlap across replaced ranges. Normalize them once
/// against the same table used for both sizing and emission.
struct Remaining<'a> {
    entries: &'a [[u8; 8]],
    gone: &'a [usize],
}

impl<'a> Remaining<'a> {
    fn after_retirement(entries: &'a [[u8; 8]], gone: &'a mut Vec<usize>) -> Self {
        gone.sort_unstable();
        gone.dedup();
        assert!(gone.is_empty() || gone[gone.len() - 1] < entries.len());
        Self { entries, gone }
    }

    fn len(&self) -> usize {
        self.entries.len() - self.gone.len()
    }
}

/// Keep the unaffected FDE rows and merge the new ones in PC order.
/// The old table is ordered, and the removed indices are sorted and distinct.
fn merge_table(
    prefix: &[u8],
    remaining: Remaining<'_>,
    added: &[(u64, u64)],
    at: u64,
    out: &mut Vec<u8>,
) -> Result<(), Failure> {
    // The table without the entries that went, and with the new in place.
    let count = remaining.len() + added.len();
    let Remaining { entries, gone } = remaining;
    out.extend_from_slice(prefix);
    out.extend_from_slice(&u32::try_from(count).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    let (mut went, mut placed) = (0, 0);
    for (index, entry) in entries.iter().enumerate() {
        let row = (entry_address::<0>(entry, at), entry_address::<4>(entry, at));
        while placed < added.len() && added[placed] < row {
            out.extend_from_slice(&encoded(added[placed], at).ok_or(Failure::Malformed)?);
            placed += 1;
        }
        if went < gone.len() && gone[went] == index {
            went += 1;
        } else {
            out.extend_from_slice(entry);
        }
    }
    for &new in &added[placed..] {
        out.extend_from_slice(&encoded(new, at).ok_or(Failure::Malformed)?);
    }
    Ok(())
}

/// A row of the table at `at`, the inverse of [`entry_address`].
fn encoded((begin, record): (u64, u64), at: u64) -> Option<[u8; 8]> {
    let begin = i32::try_from(begin.wrapping_sub(at) as i64).ok()?.to_le_bytes();
    let record = i32::try_from(record.wrapping_sub(at) as i64).ok()?.to_le_bytes();
    Some([begin[0], begin[1], begin[2], begin[3], record[0], record[1], record[2], record[3]])
}

#[test]
fn overlapping_retirements_count_each_row_once() {
    let entries = [[1; 8], [2; 8], [3; 8]];
    let mut gone = vec![2, 0, 2];
    let remaining = Remaining::after_retirement(&entries, &mut gone);
    assert_eq!(remaining.len(), 1);
    let mut bytes = Vec::new();
    merge_table(&[], remaining, &[], 0, &mut bytes).unwrap();
    assert_eq!(bytes[..4], 1u32.to_le_bytes());
    assert_eq!(bytes[4..], entries[1]);
}
