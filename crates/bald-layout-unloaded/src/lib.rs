//! Where the sections a link does not load go in the file, after the loaded
//! ones; and with `--incremental`, room after each debug section, which a
//! re-placing patch appends a changed object's contributions to in place.
//! The room is a hole in the file.

use bald_address_domains::FileOffset;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_TLS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};

/// Place the sections `order` names that a link does not load from file
/// offset `off` on, advancing it. A size a script's location counter wrapped
/// (moved backwards) leaves no file offset to place the section at.
pub fn lay_out(outsecs: &mut [OutputSection], order: &[OutputSectionId], off: &mut u64) -> anyhow::Result<()> {
    place(outsecs, order, off).map_err(|id| overflow(&outsecs[id], *off))
}

/// The error for a section without a place in a file that ends at `off`.
#[cold]
pub fn overflow(section: &OutputSection, off: u64) -> anyhow::Error {
    bald_error::invalid_invocation(format!(
        "unable to place section {} at file offset {off:#x}; check your linker script for overflows",
        section.name.escape_ascii()
    ))
}

/// [`lay_out`], or the index of a section without a place.
pub fn place(outsecs: &mut [OutputSection], order: &[OutputSectionId], off: &mut u64) -> Result<(), usize> {
    let loaded = *off;
    let mut past = false;
    let mut position = 0;
    while position < order.len() {
        let id = order[position].index();
        let section = &mut outsecs[id];
        past |= empty_past(section, loaded);
        if section.flags & SHF_ALLOC == 0 {
            let Some((start, end)) = extent(section, *off) else { return Err(id) };
            section.offset = FileOffset::new(start);
            *off = end;
        }
        position += 1;
    }
    if past {
        keep_in_file(outsecs, order, loaded);
    }
    Ok(())
}

/// Where a section that a link does not load goes if the file ends at `end`, and the new end.
fn extent(section: &OutputSection, end: u64) -> Option<(u64, u64)> {
    if section.is_nobits() {
        return Some((end, end));
    }
    let start = end.checked_next_multiple_of(section.align.max(1))?;
    Some((start, start.checked_add(section.size)?))
}

/// Whether a loaded section without bytes in the file lies past `end`.
fn empty_past(section: &OutputSection, end: u64) -> bool {
    section.offset.get() > end
        && section.flags & SHF_ALLOC != 0
        && (section.size == 0 || section.is_nobits() && section.flags & SHF_TLS != 0)
}

/// Move the sections of [`empty_past`] back: `strip` and `objcopy` refuse a
/// section or a PT_TLS past the end of the file. Their offset stays congruent
/// to their addresses, as PT_TLS needs.
#[cold]
fn keep_in_file(outsecs: &mut [OutputSection], order: &[OutputSectionId], end: u64) {
    let mut align = 1;
    let mut position = 0;
    while position < order.len() {
        let section = &outsecs[order[position].index()];
        if empty_past(section, end) {
            align = align.max(section.align);
        }
        position += 1;
    }
    let start = end - end % align;
    position = 0;
    while position < order.len() {
        let section = &mut outsecs[order[position].index()];
        if empty_past(section, end) {
            section.offset = FileOffset::new(start);
        }
        position += 1;
    }
}

/// The room after a debug section of `size` bytes. A patch that needs more
/// moves the section to the end of the file.
fn room(size: u64) -> u64 {
    size / 2 + size.clamp(4 << 10, 64 << 10)
}

/// The room left after a section beyond its own size again: so many times
/// that size, from the first to the second of these.
struct Spare(u64, u64, u64);

fn spare(name: &[u8]) -> Option<Spare> {
    match name {
        // Each patch adds all the records of the objects it places, and
        // takes none away: room for as many edits of the whole program.
        b".eh_frame" => Some(Spare(16, 16 << 10, 256 << 10)),
        // Rewritten for what the image has now.
        b".rela.dyn" => Some(Spare(4, 16 << 10, 64 << 10)),
        b".eh_frame_hdr" | b".relr.dyn" => Some(Spare(4, 8 << 10, 64 << 10)),
        // Sixteen more objects with initializers than there were.
        b".init_array" | b".fini_array" => Some(Spare(0, 128, 128)),
        _ => None,
    }
}

/// The room a link leaves after its unwind records, after their search
/// table, after its dynamic relocations and after its arrays of
/// initializers, of `size` bytes: as much again and a little (`Spare`), and
/// less of it in a small program, which it made five times as large.
pub fn unwind_room(name: &[u8], size: u64) -> u64 {
    match spare(name) {
        Some(Spare(times, least, most)) if size != 0 => size + size.saturating_mul(times).clamp(least, most),
        _ => 0,
    }
}

/// The size of a section that is `total` bytes long with its `unwind_room`.
fn without_room(name: &[u8], total: u64) -> u64 {
    let Some(Spare(times, least, most)) = spare(name) else { return total };
    // `size + size + times * size`, unless that is the least or the most.
    let size = total / (2 + times);
    let spare = size.saturating_mul(times).clamp(least, most);
    total.saturating_sub(spare) / 2
}

#[test]
fn the_room_is_taken_off_again() {
    for name in [b".eh_frame".as_slice(), b".eh_frame_hdr", b".rela.dyn", b".relr.dyn", b".init_array", b".fini_array"]
    {
        for size in (1..300_000).chain([1 << 30, (1 << 40) + 7]) {
            assert_eq!(without_room(name, size + unwind_room(name, size)), size, "{size}");
        }
    }
    // Little after what is small, and what there always was after the rest.
    assert_eq!(unwind_room(b".eh_frame", 500), 500 + (16 << 10));
    assert_eq!(unwind_room(b".eh_frame", 16 << 10), (16 << 10) + (256 << 10));
    assert_eq!(unwind_room(b".rela.dyn", 1 << 20), (1 << 20) + (64 << 10));
    assert_eq!([room(100), room(1 << 20)], [50 + (4 << 10), (1 << 19) + (64 << 10)]);
}

/// The sections `unwind_room` is left after.
fn unwinds(section: &&mut OutputSection) -> bool {
    section.flags & SHF_ALLOC != 0 && !section.is_nobits() && unwind_room(&section.name, section.size) != 0
}

/// With `slack`, lay the non-allocated sections out again from where the
/// first one starts, with room after each debug section. Returns the new end
/// of the file's section data, given the old one. With `unwind`, the
/// unwind sections that `protected_room` made longer by their room are
/// what they hold again: the room stays, as address space no section has.
pub fn add_room(slack: bool, unwind: bool, outsecs: &mut [OutputSection], order: &[OutputSectionId], end: u64) -> u64 {
    for section in outsecs.iter_mut().filter(|_| unwind).filter(unwinds) {
        section.size = without_room(&section.name, section.size);
    }
    if !slack {
        return end;
    }
    let unloaded = |section: &OutputSection| section.flags & SHF_ALLOC == 0;
    let Some(start) =
        (order.iter()).map(|&i| &outsecs[i]).filter(|s| unloaded(s) && !s.is_nobits()).map(|s| s.offset.get()).min()
    else {
        return end;
    };
    let mut cursor = start;
    for &i in order {
        let section = &mut outsecs[i];
        if !unloaded(section) || section.offset.get() < start {
            continue;
        }
        if section.is_nobits() {
            section.offset = FileOffset::new(cursor);
            continue;
        }
        cursor = align_up(cursor, section.align.max(1));
        section.offset = FileOffset::new(cursor);
        cursor += section.size;
        if section.name.starts_with(b".debug_") && section.size != 0 {
            cursor += room(section.size);
        }
    }
    cursor.max(end)
}

/// The output sections of addresses the loader makes read-only once it
/// has relocated them, other than the global offset table.
fn relocated(section: &&OutputSection) -> bool {
    section.name.starts_with(b".data.rel.ro")
}

/// The room a link with these sections leaves for a patch at the end of
/// its global offset table: a quarter of its relocated data, and 16 KiB.
pub fn protected(outsecs: &[OutputSection], arch: Arch, got_size: u64) -> u64 {
    let size: u64 = outsecs.iter().filter(relocated).map(|section| section.size).sum();
    let requested = align_up(size / 4, 16) + (16 << 10);
    if arch.is_aarch64()
        && let Some(slots) =
            outsecs.iter().find(|section| section.size != 0 && matches!(section.name.as_ref(), b".igot" | b".igot.plt"))
    {
        // Hosted input bytes have their own extent/alignment after the
        // generated GOT. Do not infer spare protected capacity around them.
        if outsecs.iter().any(|section| section.name.as_ref() == b".got" && section.inputs.any()) {
            return 0;
        }
        // Small-PIC IFUNC loads reach only 32 KiB from Page(GOT). Leave
        // space for the real GOT, every resolver slot, its alignment and
        // the worst within-page GOT offset before reserving unused bytes.
        let used = align_up(got_size, 16)
            .saturating_add(slots.size)
            .saturating_add(slots.align.max(1) - 1)
            .saturating_add(0xfff);
        return requested.min((1u64 << 15).saturating_sub(used) & !15);
    }
    requested
}

/// With `slack`, room at the end of a writable `.got`: zeros that the
/// loader makes read-only after relocation with the table. What a patch
/// must keep so (a slot it adds to the table, a changed object's
/// `.data.rel.ro` that no longer fits where it was) goes there, and not
/// in a patch segment that stays writable.
pub fn protected_room(slack: bool, arch: Arch, got_size: u64, outsecs: &mut [OutputSection]) {
    if !slack {
        return;
    }
    // And room after the unwind records and their table, for as long as
    // the addresses are being given out (`add_room`).
    for section in outsecs.iter_mut().filter(unwinds) {
        section.size += unwind_room(&section.name, section.size);
    }
    let room = protected(outsecs, arch, got_size);
    let table = |section: &&mut OutputSection| {
        section.name.as_ref() == b".got" && section.flags & bald_elf_types::SHF_WRITE != 0 && !section.is_nobits()
    };
    if let Some(table) = outsecs.iter_mut().find(table) {
        table.size = align_up(table.size, 16) + room;
    }
}

/// The rooms `add_room` left, up to `end`: no section covers them and a full
/// link writes nothing there, so the finished file reads as zeros in them.
pub fn rooms(outsecs: &[OutputSection], order: &[OutputSectionId], end: u64) -> Vec<(u64, u64)> {
    let mut rooms = Vec::new();
    let mut pending: Option<(u64, u64)> = None;
    let mut previous_end = 0;
    for &i in order {
        let section = &outsecs[i];
        if section.flags & SHF_ALLOC != 0 || section.is_nobits() {
            continue;
        }
        let offset = section.offset.get();
        // Only add_room's monotone, disjoint layout proves that a gap is
        // vacant. A later section could otherwise invalidate any earlier gap.
        if offset < previous_end {
            return Vec::new();
        }
        let Some(next) = offset.checked_add(section.size).filter(|&next| next <= end) else {
            return Vec::new();
        };
        previous_end = next;
        rooms.extend(pending.take().filter(|&(_, stop)| offset >= stop));
        if section.name.starts_with(b".debug_") && section.size != 0 {
            pending = next.checked_add(room(section.size)).map(|stop| (next, stop));
        }
    }
    rooms.extend(pending.filter(|&(_, stop)| end >= stop));
    rooms
}
