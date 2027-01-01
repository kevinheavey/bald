//! Code a patch frees traps, as the full link's slack does: what a changed
//! object's old function held is zeroed (`udf #0`) before the new atoms and
//! thunks are written over it, so a stale pointer into it faults rather
//! than running old code. Freed data is zeroed likewise, as the full link
//! leaves the room past an atom: a smaller atom written over its old self
//! leaves no stale tail.

use bald_failure::Failure;
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_image::overlay::Overlay;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_state::StateView;
use rustc_hash::FxHashSet;

pub fn fill(
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    state: &StateView<'_>,
    mini: &Mini,
    writes: &[(u64, u64)],
) -> Result<(), String> {
    // Bytes that the new image will overwrite need no clearing first.
    // Subtract exact writes, retaining traps/zeros in every freed tail/gap.
    let covered = bald_macho_incr_ranges::Ranges::new(
        &writes
            .iter()
            .map(|&(at, len)| Ok((at, at.checked_add(len).ok_or("a write extent overflows")?)))
            .collect::<Result<Vec<_>, String>>()?,
    );
    // An atom another object's identical code was folded into keeps its
    // bytes unless something new starts there.
    let starts: FxHashSet<u64> =
        (mini.placed.iter().map(|(_, _, atom)| atom.addr)).chain(mini.thunks.iter().map(|thunk| thunk.at)).collect();
    // Code, and plain data in the sections whose atoms a patch may move:
    // not literals, which a new copy may share, nor the sections the
    // runtime reads as arrays.
    let cleared = |address: u64| {
        image.sections.iter().any(|section| {
            let kind = section.flags & bald_macho_types::SECTION_TYPE;
            let code = section.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0
                && kind != bald_macho_types::S_SYMBOL_STUBS;
            let data = kind == bald_macho_types::S_REGULAR
                && section.offset != 0
                && !bald_macho_types::SectionKind::EhFrame.is(&section.sectname)
                && bald_macho_core::section_policy(&section.segname, &section.sectname, section.flags).can_place();
            (code || data) && (section.addr..section.addr + section.size).contains(&address)
        })
    };
    for object in mini.old.recorded().chain(&mini.removed) {
        for atom in state.atoms(*object) {
            let overlay = &mut *overlay;
            clear_slot(
                &atom,
                &covered,
                |a| starts.contains(&a),
                cleared,
                |a| image.file_offset(a),
                || {
                    let trap = image.head.arch() == bald_macho_core::Arch::X86_64
                        && image.sections.iter().any(|s| {
                            s.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0
                                && (s.addr..s.addr + s.size).contains(&atom.addr)
                        });
                    move |at, len| overlay.fill(at, len, trap)
                },
            )?;
        }
    }
    Ok(())
}

/// Pad `__eh_frame` where a patch changed it: the freed slots of changed
/// and removed objects' frames, and the rest of each new frames atom's
/// slot. Zeros there would end the section for readers that walk it, and
/// stale FDEs would still claim their old functions; the full link pads its
/// slack the same way. Call it once every new atom is written.
pub fn pad_frames(
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    state: &StateView<'_>,
    mini: &Mini,
) -> Result<(), String> {
    let Some(section) = (image.sections.iter())
        .find(|section| section.offset != 0 && bald_macho_types::SectionKind::EhFrame.is(&section.sectname))
    else {
        return Ok(());
    };
    let inside = |address: u64| (section.addr..section.addr + section.size).contains(&address);
    let old = (mini.old.recorded().chain(&mini.removed)).flat_map(|&object| state.atoms(object));
    let new = mini.placed.iter().map(|(_, _, atom)| *atom);
    let mut slots: Vec<(u64, u64)> = (old.chain(new.clone()))
        .filter(|atom| inside(atom.addr))
        .map(|atom| (atom.addr, atom.addr + atom.slot.max(atom.size)))
        .collect();
    if slots.is_empty() {
        return Ok(());
    }
    slots.sort_unstable();
    let mut live: Vec<(u64, u64)> =
        new.filter(|atom| inside(atom.addr)).map(|atom| (atom.addr, atom.addr + atom.size)).collect();
    live.sort_unstable();
    let starts: Vec<u64> = live.iter().map(|&(from, _)| from).collect();
    let mut live = live.into_iter().peekable();
    // `after`: the new atom (or record) the gap follows, if any.
    let pad = |overlay: &mut Overlay<'_, '_>, from: u64, to: u64, after: Option<u64>| -> Result<(), String> {
        if to <= from {
            return Ok(());
        }
        let mut bytes = vec![0; usize::try_from(to - from).map_err(|_| "a frames gap is too large")?];
        let at = image.file_offset(from).ok_or("a frames gap lies outside the file")?;
        if !bald_macho_unwind::padding_cie(&mut bytes) {
            // Too small for a record of its own: the atom's last record
            // takes the gap as DW_CFA_nop instructions.
            let start = after.and_then(|start| image.file_offset(start)).ok_or("a frames gap is too small to pad")?;
            let atom = overlay.peek(start, (at - start) as usize).ok_or("a frames atom cannot be read")?;
            let mut record = 0;
            let length = loop {
                let length = bald_binary_read::read_u32_le(&atom, record).ok_or("bad frames")?;
                match (record + 4).checked_add(length as usize) {
                    Some(end) if end == atom.len() && length != 0 => break length,
                    Some(end) if end < atom.len() && length != 0 => record = end,
                    _ => return Err("a frames atom does not end on a record".into()),
                }
            };
            let length = length.checked_add(bytes.len() as u32).filter(|&length| length < u32::MAX);
            let length = length.ok_or("a frames record cannot grow")?;
            overlay.write(start + record as u64, &length.to_le_bytes()).map_err(|_| "a frames record cannot grow")?;
        }
        overlay.write(at, &bytes).map_err(|_| String::from("a frames gap cannot be padded"))
    };
    let mut at = 0;
    while at < slots.len() {
        // Slots do not overlap, but adjacent ones are padded as one run.
        let (start, mut end) = slots[at];
        at += 1;
        loop {
            while at < slots.len() && slots[at].0 <= end {
                end = end.max(slots[at].1);
                at += 1;
            }
            // An earlier patch's padding can run on past these slots, into
            // ones freed since: the zeros it leaves would end the section.
            let next = after_zeros(image, overlay, end, section.addr + section.size)?;
            if next == end {
                break;
            }
            end = next;
        }
        let (mut cursor, mut after) = (start, None);
        while let Some(&(from, to)) = live.peek().filter(|&&(from, _)| from < end) {
            live.next();
            pad(overlay, cursor, from, after)?;
            (cursor, after) = (cursor.max(to), Some(from));
        }
        pad(overlay, cursor, end, after)?;
    }
    // The full link leaves its last object's slack as zeros, a terminator
    // after the frames it wrote: frames placed past it need it padded too.
    let (Some(&last), Some(base)) = (starts.last(), image.file_offset(section.addr)) else {
        return Ok(());
    };
    let bytes = overlay.peek(base, (last - section.addr) as usize).ok_or("the frames cannot be read")?;
    let (mut at, mut record) = (0, None);
    while let Some(word) = bytes.get(at..at + 4) {
        match u32::from_le_bytes(word.try_into().unwrap()) {
            u32::MAX => break,
            0 => {
                let from = section.addr + at as u64;
                let to = starts[starts.partition_point(|&start| start <= from)];
                pad(overlay, from, to, record)?;
                (at, record) = ((to - section.addr) as usize, None);
            }
            length => {
                record = Some(section.addr + at as u64);
                at += 4 + length as usize;
            }
        }
    }
    Ok(())
}

/// Where the record after the zeros at `from` starts: `from` itself if there
/// are none, or if they go on to `end`, as the section's terminator does.
fn after_zeros(image: &OutputImage, overlay: &Overlay<'_, '_>, from: u64, end: u64) -> Result<u64, String> {
    const STEP: u64 = 4096;
    let mut at = from.next_multiple_of(4);
    while at < end {
        let len = STEP.min(end - at);
        let bytes = (image.file_offset(at).and_then(|offset| overlay.peek(offset, len as usize)))
            .ok_or("the frames cannot be read")?;
        // Records are aligned to four bytes and start with their length.
        if let Some(word) = bytes.chunks(4).position(|word| word != &[0; 4][..word.len()]) {
            return Ok(at + 4 * word as u64);
        }
        at += len;
    }
    Ok(from)
}

#[inline(always)]
fn clear_slot<F: FnMut(u64, u64) -> Result<(), Failure>>(
    atom: &bald_macho_incr_state::AtomState,
    covered: &bald_macho_incr_ranges::Ranges,
    starts: impl FnOnce(u64) -> bool,
    cleared: impl FnOnce(u64) -> bool,
    file_offset: impl FnOnce(u64) -> Option<u64>,
    fill: impl FnOnce() -> F,
) -> Result<(), &'static str> {
    if (atom.shared && !starts(atom.addr)) || !cleared(atom.addr) {
        return Ok(());
    }
    let at = file_offset(atom.addr).ok_or("a freed atom lies outside the file")?;
    let end = at.checked_add(atom.slot).ok_or("an old slot overflows")?;
    clear_gaps(covered, at, end, fill()).map_err(|_| "a freed atom cannot be cleared")
}

/// Fill each part of `[at, end)` that `covered` leaves free, until one fails.
#[inline(always)]
fn clear_gaps(
    covered: &bald_macho_incr_ranges::Ranges,
    at: u64,
    end: u64,
    mut fill: impl FnMut(u64, u64) -> Result<(), Failure>,
) -> Result<(), Failure> {
    for (from, to) in covered.gaps(at, end) {
        fill(from, to - from)?;
    }
    Ok(())
}
