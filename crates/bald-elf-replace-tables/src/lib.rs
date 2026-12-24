//! The image tables a re-placing patch rebuilds: `.eh_frame`, its search
//! table, `.rela.dyn` and the program headers.

use bald_elf_replace_elf::{Rela, Segment, Writes};
use bald_elf_replace_headers::{Address, ByteLen, FileOffset, LoadedTable, Rela as RelaTable, Relr, Tables};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan, replaced};
use bald_elf_replace_stage::{Stage, resolvers_last, stage};
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELA, DT_RELACOUNT, DT_RELASZ, PF_R, PF_W, PF_X, PT_GNU_EH_FRAME, PT_LOAD};
use rayon::prelude::*;

fn segment_at(image: &Image<'_>, index: usize) -> u64 {
    image.elf.header.phoff + (index * bald_elf_replace_elf::SEGMENT_SIZE) as u64
}

#[allow(clippy::too_many_arguments)]
pub fn rewrite(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &mut State,
    first: bool,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    (dynamic_relas, repointed): (&[Rela], &Old),
    exports: Option<&bald_elf_replace_dynsym::Rebuilt>,
    (packs_relative, lld): (bool, bool),
    writes: &mut Writes,
) -> Result<Tables, String> {
    let (eh_size, hdr_size) = bald_elf_replace_unwind::rewrite(par, image, state, first, objects, plan, lld, writes)?;
    let index = image.eh_frame_header().ok_or("the image has no PT_GNU_EH_FRAME")?;
    let hdr = Segment {
        kind: PT_GNU_EH_FRAME,
        flags: PF_R,
        offset: state.eh_frame_hdr.offset(),
        vaddr: state.eh_frame_hdr.vaddr(),
        filesz: hdr_size,
        memsz: hdr_size,
        align: 4,
    };
    writes.put(segment_at(image, index), hdr.encode().to_vec());
    let (entries, arrays) = bald_elf_replace_arrays::commit(par, image, state, &plan.arrays, writes)?;
    let dynamic_relas = [dynamic_relas, &entries].concat();
    // The words that are `repointed` have new entries, as what is laid out again has.
    let renewed: Vec<_> = objects.iter().copied().chain(objects.first().map(|o| (o.0, repointed))).collect();
    let (rela_dyn, relr) =
        rela_dyn(par, image, state, &renewed, (plan, &dynamic_relas), (exports, packs_relative), writes)?;
    // A thread-local template laid out afresh: the loader's segment, and
    // the two sections that are its parts.
    let mut moved = exports.map(|e| e.sections.clone()).unwrap_or_default();
    moved.extend(arrays);
    if let Some(template) = plan.template {
        let index = (0..image.elf.segments.len()).find(|&i| image.elf.segments[i].kind == bald_elf_types::PT_TLS);
        let index = index.ok_or("the image has no thread-local segment")?;
        let offset = image.elf.offset_of(template.start).or_else(|| {
            let within = template.start.checked_sub(state.data.vaddr()).filter(|&at| at < state.data.capacity())?;
            Some(state.data.offset() + within)
        });
        let offset = offset.ok_or("the thread-local template is not in the file")?;
        let segment = Segment {
            kind: bald_elf_types::PT_TLS,
            flags: PF_R,
            offset,
            vaddr: template.start,
            filesz: template.initialized,
            memsz: template.size,
            align: template.align,
        };
        writes.put(segment_at(image, index), segment.encode().to_vec());
        // The protected reserve belongs to .got until the template
        // takes a suffix. No file byte may also belong to .tdata.
        if (state.relro.vaddr()..state.relro.end()).contains(&template.start) {
            let got = image.elf.sections[image.elf.find(b".got").ok_or("missing protected GOT")?];
            let size = template.start.checked_sub(got.addr).ok_or("template precedes the GOT")?;
            if size > got.size || got.offset.checked_add(size) != Some(offset) {
                return Err("template is outside the GOT reserve".into());
            }
            moved.push((b".got", (got.addr, got.offset, size)));
        }
        moved.push((b".tdata", (template.start, offset, template.initialized)));
        let zeroed = template.size - template.zeroed;
        moved.push((b".tbss", (template.start + template.zeroed, offset + template.initialized, zeroed)));
    }
    if first {
        // The segments are laid out on the image's own page size, which an
        // AArch64 loader may hold them to.
        let pages = image.elf.segments.iter().filter(|s| s.kind == PT_LOAD).map(|s| s.align).max();
        let x86_64 = image.machine == Some(bald_elf_replace_arch::Machine::X86_64);
        let align = if x86_64 { 0x1000 } else { pages.unwrap_or(0).max(0x1000) };
        let spare = image.spare_segments();
        for (n, (area, flags)) in
            [(state.code, PF_R | PF_X), (state.rodata, PF_R), (state.data, PF_R | PF_W)].into_iter().enumerate()
        {
            let load = Segment {
                kind: PT_LOAD,
                flags,
                offset: area.offset(),
                vaddr: area.vaddr(),
                filesz: area.capacity(),
                memsz: area.capacity(),
                align,
            };
            writes.put(segment_at(image, spare[n]), load.encode().to_vec());
        }
    }
    Ok(Tables {
        eh_frame: LoadedTable::from_area(state.eh_frame, eh_size),
        eh_frame_hdr: LoadedTable::from_area(state.eh_frame_hdr, hdr_size),
        rela_dyn,
        relr,
        dynamic: moved,
        tls_align: tls_alignments(plan.template),
        versioned: exports.and_then(|e| e.versioned),
    })
}

/// `.rela.dyn` without the changed objects' old entries and with their new
/// ones, relative relocations first.
type RelocationTables = (Option<LoadedTable<RelaTable>>, Option<LoadedTable<Relr>>);
fn rela_dyn(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &mut State,
    objects: &[(&Object<'_>, &Old)],
    (plan, dynamic_relas): (&Plan, &[Rela]),
    (exports, packs_relative): (Option<&bald_elf_replace_dynsym::Rebuilt>, bool),
    writes: &mut Writes,
) -> Result<RelocationTables, String> {
    let set = |writes: &mut Writes, tag: i64, value: u64| -> Result<(), String> {
        let dynamic = image.dynamic.as_ref().ok_or("the image has no .dynamic")?;
        let (at, _) = dynamic.get(tag as u64).ok_or("a dynamic entry is missing")?;
        writes.put(at + 8, value.to_le_bytes().to_vec());
        Ok(())
    };
    let old = replaced::<false>(objects);
    let in_old = |address: u64| old.contains(address) || bald_elf_replace_arrays::gone(&plan.arrays, address);
    // The relative ones a link packs are in a table of their own.
    let relative = image.machine.ok_or("the image's machine is not re-placed")?.kinds().relative;
    let (new, relr) =
        bald_elf_replace_relr::rewrite(image, state, &in_old, dynamic_relas, relative, packs_relative, writes)?;
    let relr = relr.map(|(address, offset, len)| LoadedTable::new(Address(address), FileOffset(offset), ByteLen(len)));
    // Where nothing renumbers the symbols, the table the last patch left
    // is changed where this one changes it.
    let made = writes.bytes.len();
    let plain = exports.is_none() && plan.template.is_none();
    let changed = if plain { in_place(par, image, state, &in_old, &new, writes) } else { None };
    if let Some((updated, relative)) = changed {
        let size = updated.used();
        if cfg!(debug_assertions) {
            // A debug build makes the table whole too, and compares them.
            let relative_kind = image.machine.ok_or("the image's machine is not re-placed")?.kinds().relative;
            let current = image.rela_dyn().map(|(_, records)| records).unwrap_or_default();
            let kept = current.into_iter().filter(|r| !in_old(r.offset));
            let mut whole: Vec<Rela> = kept.chain(new.iter().copied()).collect();
            let mut bytes =
                image.elf.data[state.rela_dyn.offset() as usize..][..state.rela_dyn.used() as usize].to_vec();
            bytes.resize(size as usize, 0);
            for (at, put) in &writes.bytes[made..] {
                let at = (at - state.rela_dyn.offset()) as usize;
                let end = (at + put.len()).min(bytes.len());
                bytes[at.min(end)..end].copy_from_slice(&put[..end - at.min(end)]);
            }
            let records = bytes.as_chunks::<{ bald_elf_replace_elf::RELA_SIZE }>().0;
            let mut patched: Vec<Rela> = records.iter().filter_map(|record| Rela::read(record, 0)).collect();
            let first_other = patched.iter().position(|r| r.kind != relative_kind).unwrap_or(patched.len());
            assert!(first_other as u64 == relative, "the relative relocations are miscounted");
            assert!(patched[first_other..].iter().all(|r| r.kind != relative_kind), "a relative record is late");
            let order = |r: &Rela| (r.offset, r.kind, r.sym, r.addend);
            whole.sort_unstable_by_key(order);
            patched.sort_unstable_by_key(order);
            assert!(whole == patched, "the dynamic relocations differ");
        }
        state.rela_dyn = updated;
        set(writes, DT_RELASZ, size)?;
        set(writes, DT_RELACOUNT, relative)?;
        return Ok((Some(LoadedTable::from_area(state.rela_dyn, size)), relr));
    }
    writes.bytes.truncate(made);
    // A shared object may have too many nonrelative bindings for
    // in-place edits. Without symbol or TLS changes, the full rewrite
    // can still reuse the encodings of the surviving rows.
    if plain
        && plan.thread_own.is_empty()
        && new.len() <= 4096
        && let Some((parts, count)) = retained_table(par, image, state, &in_old, relative, &new)
    {
        let size = parts.iter().map(|p| p.len() as u64).sum();
        let area = state.rela_dyn.with_used(size).ok_or("the moved .rela.dyn is full")?;
        state.rela_dyn = area;
        let mut at = area.offset();
        for part in parts {
            let len = part.len() as u64;
            writes.put(at, part);
            at += len;
        }
        set(writes, DT_RELA, area.vaddr())?;
        set(writes, DT_RELASZ, area.used())?;
        set(writes, DT_RELACOUNT, count)?;
        return Ok((Some(LoadedTable::from_area(area, size)), relr));
    }
    let renumbered = exports.map(|e| e.index.as_slice());
    let Some((_, current)) = image.rela_dyn_in(Some(par)) else {
        if new.is_empty() {
            return Ok((None, relr));
        }
        return Err("the image has no .rela.dyn for new dynamic relocations".into());
    };
    let dynamic = image.dynamic.as_ref().ok_or("the image has no .dynamic")?;
    // An import that goes takes the entries of the slots it was bound through.
    let unimported = |sym: u32| exports.is_some_and(|e| e.unimported.contains(&sym));
    // A template laid out afresh lays out every object that reads a
    // thread-local: a slot for an exported one that none reads now goes.
    let symbols = image.dynsym.and_then(|table| image.elf.symbols(par, table)).unwrap_or_default();
    let kinds = image.machine.ok_or("the image's machine is not re-placed")?.kinds();
    let unread = |r: &Rela| {
        plan.template.is_some()
            && image.tls_calls == bald_elf_replace_elf::TlsCalls::Relax
            && r.kind == kinds.thread_offset
            && symbols.get(r.sym as usize).is_some_and(|symbol| r.sym != 0 && symbol.shndx != 0)
            && !plan.thread_slots.contains(&r.offset)
    };
    let kept = |r: &Rela| !in_old(r.offset) && !unimported(r.sym) && !unread(r);
    let mut records: Vec<Rela> = current.into_iter().filter(kept).collect();
    bald_elf_replace_tls::retell(image, &plan.thread_own, &mut records, writes)?;
    records.extend_from_slice(&new);
    // The records name the image's own symbols until the renumbering below.
    resolvers_last(image, &mut records);
    // Each names its symbol where the patch put it: an export among the
    // others again, an import the patch adds after the image's.
    // A slot that bound an export the patch removes goes with it: nothing
    // refers to the name any more.
    let removed =
        |sym: u32| renumbered.and_then(|index| index.get(sym as usize).copied()) == Some(bald_elf_replace_unbind::GONE);
    records.retain(|record| !removed(record.sym));
    for record in records.iter_mut().filter(|_| renumbered.is_some()) {
        record.sym = bald_elf_replace_unbind::renumbered(renumbered.unwrap_or_default(), record.sym)?;
    }
    let ordered = Ordered::new(&mut records, kinds.relative);
    let bytes = encode(par, ordered.records);
    let size = bytes.len() as u64;
    state.rela_dyn = state.rela_dyn.with_used(size).ok_or("the moved .rela.dyn is full")?;
    writes.put(state.rela_dyn.offset(), bytes);
    set(writes, DT_RELA, state.rela_dyn.vaddr())?;
    set(writes, DT_RELASZ, size)?;
    if dynamic.get(DT_RELACOUNT as u64).is_some() {
        set(writes, DT_RELACOUNT, ordered.prefix().len() as u64)?;
    }
    Ok((Some(LoadedTable::from_area(state.rela_dyn, size)), relr))
}

/// Reproduce the full stable partition. Each half consists of its
/// surviving old rows in wire order followed by the corresponding new
/// rows in input order. Check the claimed partition against every row.
fn retained_table(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &State,
    gone: &(dyn Fn(u64) -> bool + Sync),
    relative: u32,
    new: &[Rela],
) -> Option<(Vec<Vec<u8>>, u64)> {
    use bald_elf_replace_elf::{RELA_SIZE, span};
    let area = state.rela_dyn;
    let dynamic = image.dynamic.as_ref()?;
    if area.used() < (RELA_SIZE as u64) << 16
        || !area.used().is_multiple_of(RELA_SIZE as u64)
        || dynamic.get(DT_RELA as u64)?.1 != area.vaddr()
        || dynamic.get(DT_RELASZ as u64)?.1 != area.used()
        || image.elf.offset_of(area.vaddr())? != area.offset()
    {
        return None;
    }
    let bytes = span(image.elf.data, area.offset(), area.used())?;
    let split = usize::try_from(image.relative_count()?).ok()?.checked_mul(RELA_SIZE)?;
    let (prefix, suffix) = bytes.split_at_checked(split)?;
    let mut parts = Vec::new();
    let mut count = 0;
    for (rows, first) in [(prefix, true), (suffix, false)] {
        let copy = |chunk: &[u8]| {
            let mut start = 0;
            let mut part = Vec::with_capacity(chunk.len());
            for (i, row) in chunk.as_chunks::<RELA_SIZE>().0.iter().enumerate() {
                let r = Rela::read(row, 0)?;
                if (r.kind == relative) != first {
                    return None;
                }
                if gone(r.offset) {
                    part.extend_from_slice(&chunk[start..i * RELA_SIZE]);
                    start = (i + 1) * RELA_SIZE;
                }
            }
            part.extend_from_slice(&chunk[start..]);
            Some(part)
        };
        let kept = par.chunks(rows, 8192 * RELA_SIZE).map(copy).collect::<Option<Vec<_>>>()?;
        parts.extend(kept);
        let coming = || new.iter().filter(|r| (r.kind == relative) == first);
        let mut after = Vec::new();
        if !first {
            // The rows that run resolvers end the table, in one short run.
            let late = |r: &Rela| stage(image, r) > Stage::Ordinary;
            if coming().any(late) {
                return None;
            }
            for part in parts.iter_mut().rev() {
                let rows = part.as_chunks::<RELA_SIZE>().0;
                let ordinary = rows
                    .iter()
                    .rposition(|row| !Rela::read(row, 0).is_some_and(|r| late(&r)))
                    .map_or(0, |last| last + 1);
                after.push(part.split_off(ordinary * RELA_SIZE));
                if ordinary != 0 {
                    break;
                }
            }
        }
        parts.push(coming().flat_map(|r| r.encode()).collect());
        parts.extend(after.into_iter().rev());
        if first {
            count = parts.iter().map(|p| (p.len() / RELA_SIZE) as u64).sum();
        }
    }
    Some((parts, count))
}

// A shared object can have a million nonrelative bindings. Encode the
// ordered records directly into their final positions in the write.
fn encode(par: &bald_par::Par, records: &[Rela]) -> Vec<u8> {
    use bald_elf_replace_elf::RELA_SIZE;
    if records.len() < 1 << 16 {
        return records.iter().flat_map(|r| r.encode()).collect();
    }
    let mut bytes = vec![0; records.len() * RELA_SIZE];
    par.chunks_mut(&mut bytes, RELA_SIZE)
        .zip(par.iter(records))
        .for_each(|(at, row)| at.copy_from_slice(&row.encode()));
    bytes
}

macro_rules! table_extent {
    ($data:expr, $area:ident, $tagged:ident, $relative:expr, $table:ident, $count:ident, $split:ident) => {
        let $table = bald_elf_replace_elf::span($data, $area.offset(), $area.used())
            .filter(|_| $tagged == ($area.vaddr(), $area.used()))?;
        let ($count, $split) = ($table.len() / SIZE, usize::try_from($relative?).ok()?);
        // The others are few: a link binds what it can itself.
        if $split > $count || $count - $split > 1 << 12 {
            return None;
        }
    };
}

macro_rules! fill_relatives {
    ($split:ident, $holes:ident, $coming:ident, $record:ident, $writer:expr, $relatives:ident) => {
        let $relatives = $split - $holes.len() + $coming.len();
        let mut put = $writer;
        // A new record in each hole, and the rest after the last.
        let filled = $holes.len().min($coming.len());
        for (&hole, record) in $holes.iter().zip(&$coming) {
            put(hole, record);
        }
        for (n, record) in $coming[filled..].iter().enumerate() {
            put($split + n, record);
        }
        // The holes left are filled from the end, which closes up.
        let mut last = ($relatives..$split).rev().filter(|i| $holes.binary_search(i).is_err());
        for &hole in $holes[filled..].iter().filter(|&&hole| hole < $relatives) {
            put(hole, &$record(last.next()?)?);
        }
    };
}

/// Change the table an earlier patch left where this one changes it:
/// records at addresses `gone` holds of go, and `new` come. A
/// position-independent image has a million, of which a patch changes a
/// few, and the loader takes them in any order with the relative ones
/// first and those that run a resolver last: a relative record that comes
/// takes the place of one that goes, and the few that are not relative are
/// written after the others, in the order of their `Stage`. Returns the
/// table's size and how many are relative, or `None` where the table is
/// not one to change so.
fn in_place(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &State,
    gone: &(dyn Fn(u64) -> bool + Sync),
    new: &[Rela],
    writes: &mut Writes,
) -> Option<(bald_elf_replace_spans::cursor::Area, u64)> {
    const SIZE: usize = bald_elf_replace_elf::RELA_SIZE;
    let dynamic = image.dynamic.as_ref()?;
    let relative = image.machine?.kinds().relative;
    let (area, tagged) = (state.rela_dyn, (dynamic.get(DT_RELA as u64)?.1, dynamic.get(DT_RELASZ as u64)?.1));
    table_extent!(image.elf.data, area, tagged, image.relative_count(), table, count, split);
    let record = |i: usize| Rela::read(table, i * SIZE);
    let goes = |&i: &usize| record(i).is_none_or(|record| gone(record.offset));
    let holes: Vec<usize> = par.into_iter(0..split).with_min_len(1 << 12).filter(goes).collect();
    let (coming, mut others): (Vec<Rela>, Vec<Rela>) = new.iter().partition(|record| record.kind == relative);
    fill_relatives!(
        split,
        holes,
        coming,
        record,
        |at: usize, record: &Rela| writes.put(area.offset() + (at * SIZE) as u64, record.encode().to_vec()),
        relatives
    );
    let kept = (split..count).filter_map(record).filter(|record| !gone(record.offset));
    others.splice(0..0, kept);
    resolvers_last(image, &mut others);
    let size = ((relatives + others.len()) * SIZE) as u64;
    let bytes: Vec<u8> = others.iter().flat_map(|record| record.encode()).collect();
    writes.put(area.offset() + (relatives * SIZE) as u64, bytes);
    Some((area.with_used(size)?, relatives as u64))
}

/// A stable partition and its split point. Only immutable projections escape.
/// The in-place writer has a separate differential check against the old image.
struct Ordered<'a> {
    records: &'a [Rela],
    split: usize,
}
impl<'a> Ordered<'a> {
    fn new(records: &'a mut [Rela], relative: u32) -> Self {
        records.sort_by_key(|r| r.kind != relative);
        let split = records.partition_point(|r| r.kind == relative);
        Self { records, split }
    }
    fn prefix(&self) -> &[Rela] {
        &self.records[..self.split]
    }
}

#[test]
fn relative_prefix_matches_stable_wire_order() {
    for (kinds, split, order) in
        [(&[][..], 0, &[][..]), (&[2, 2], 2, &[0, 1]), (&[3, 1], 0, &[0, 1]), (&[3, 2, 2, 1, 2], 3, &[1, 2, 4, 0, 3])]
    {
        let mut records: Vec<_> =
            kinds.iter().enumerate().map(|(n, &kind)| Rela { kind, offset: n as u64, sym: 0, addend: 0 }).collect();
        let ordered = Ordered::new(&mut records, 2);
        assert_eq!(ordered.prefix().len(), split);
        assert_eq!(ordered.records.iter().map(|r| r.offset).collect::<Vec<_>>(), order);
    }
}

#[inline(always)]
fn tls_alignments(template: Option<bald_elf_replace_tls::Rebuilt>) -> Option<(u64, u64)> {
    template.map(|t| (t.initialized_align, t.zeroed_align))
}

#[cfg(test)]
mod replay;
