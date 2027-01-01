//! Appending to an image in the room after its sections: new function
//! bodies with their names, and new custom sections at its end.
use crate::Image;
use crate::edit::Writes;
use bald_binary_write::write_uleb128 as leb;
use bald_wasm_replace_check::indices::{FunctionIndex, TableSlot};
use bald_wasm_room::uleb;

/// A slot's body: `bytes` filled to `span` (`fill_slot`).
pub fn padded(bytes: &[u8], span: usize) -> Option<Vec<u8>> {
    (bytes.last() == Some(&0x0b) && bytes.len() <= span).then(|| {
        let mut body = vec![0; span];
        body[..bytes.len()].copy_from_slice(bytes);
        bald_wasm_incr_fingerprint::fill_slot(&mut body, bytes.len());
        body
    })
}

/// A slot's body that calls function `target`, of type `ty`, with its
/// arguments: what an outgrown slot holds.
pub fn thunk(image: &Image<'_>, ty: u32, target: FunctionIndex, span: usize) -> Option<Vec<u8>> {
    let params = image.params.get(ty as usize).copied().flatten()?;
    let mut body = vec![0];
    for i in 0..params {
        body.push(0x20);
        leb(&mut body, u64::from(i));
    }
    body.push(0x10);
    body.extend(bald_wasm_room::padded(target.0));
    body.push(0x0b);
    padded(&body, span)
}

fn leb_len(value: u64) -> usize {
    let mut out = Vec::new();
    leb(&mut out, value);
    out.len()
}

/// Append `bodies` to CODE, in the room after it.
pub fn code(
    image: &Image<'_>,
    bytes: &[u8],
    bodies: &[(u32, Vec<u8>, u32)],
    writes: &mut Writes,
    placed_at: &mut hashbrown::HashMap<u32, (usize, usize)>,
) -> Result<(), String> {
    if bodies.is_empty() {
        return Ok(());
    }
    let code_index = image.sections.iter().position(|s| s.id == 10).ok_or("no CODE")?;
    let code = image.sections[code_index];
    if !image.is_room(code_index + 1) || code.payload - code.start != 6 {
        return Err("CODE has no room after it".into());
    }
    let room = image.sections[code_index + 1];
    let count = image.bodies.len() as u64 + bodies.len() as u64;
    let mut at = code.payload;
    let old_count = uleb(bytes, &mut at).ok_or("CODE is unreadable")?;
    if leb_len(count) != leb_len(old_count) {
        return Err("CODE's function count would need another byte".into());
    }
    let mut tail = Vec::new();
    for (ordinal, body, _) in bodies {
        let slot = bald_wasm_incr_fingerprint::slot(body.len() as u64) as usize;
        let body = padded(body, slot).ok_or("a function does not end")?;
        leb(&mut tail, body.len() as u64);
        placed_at.insert(*ordinal, (code.end + tail.len(), slot));
        tail.extend(body);
    }
    let left =
        (room.end - room.start).checked_sub(tail.len() + bald_wasm_room::FRAMING).ok_or("CODE's room is used up")?;
    let mut count_bytes = Vec::new();
    leb(&mut count_bytes, count);
    writes.push((code.payload as u64, count_bytes));
    let code_len = (code.end - code.payload + tail.len()) as u32;
    writes.push((code.start as u64 + 1, bald_wasm_room::padded(code_len).to_vec()));
    let mut room_bytes = tail;
    room_bytes.push(0);
    room_bytes.extend(bald_wasm_room::padded((1 + bald_wasm_room::NAME.len() + left) as u32));
    room_bytes.push(bald_wasm_room::NAME.len() as u8);
    room_bytes.extend(bald_wasm_room::NAME.as_bytes());
    writes.push((code.end as u64, room_bytes));
    Ok(())
}

/// Append new custom sections `made` (name, contents) at `size`, the
/// output's end, each with room after it; returns the new size.
pub fn sections(mut size: u64, made: Vec<(String, Vec<u8>)>, writes: &mut Writes) -> Result<u64, String> {
    for (name, contents) in made {
        let mut section = vec![0];
        let payload = 1 + name.len() + contents.len();
        section.extend(bald_wasm_room::padded(u32::try_from(payload).map_err(|_| "a debug section is too large")?));
        leb(&mut section, name.len() as u64);
        section.extend(name.as_bytes());
        section.extend(contents.iter());
        let room = contents.len() / 2 + (64 << 10);
        section.push(0);
        section.extend(bald_wasm_room::padded((1 + bald_wasm_room::NAME.len() + room) as u32));
        section.push(bald_wasm_room::NAME.len() as u8);
        section.extend(bald_wasm_room::NAME.as_bytes());
        section.resize(section.len() + room, 0);
        writes.push((size, section.clone()));
        size += section.len() as u64;
    }
    Ok(size)
}

/// The functions that a patch adds to the table, in order.
#[derive(Default)]
pub struct NewSlots {
    functions: Vec<FunctionIndex>,
    places: hashbrown::HashMap<FunctionIndex, usize>,
}

impl NewSlots {
    pub fn functions(&self) -> &[FunctionIndex] {
        &self.functions
    }

    /// Where among them `index` is, added if it is new.
    fn place(&mut self, index: FunctionIndex) -> usize {
        *self.places.entry(index).or_insert_with(|| {
            self.functions.push(index);
            self.functions.len() - 1
        })
    }
}

/// Function `index`'s table slot: the one it has, or a new one after the
/// element segment's, recorded in `added`.
pub fn table_slot(image: &Image<'_>, added: &mut NewSlots, index: FunctionIndex) -> Result<TableSlot, String> {
    select_slot(
        image.table.get(&index).copied(),
        image.elements,
        (image.table_base, image.limits.map(|l| l.1)),
        added,
        index,
    )
    .ok_or_else(|| "the table has no one element segment to grow".into())
}

#[inline(always)]
fn select_slot(
    existing: Option<TableSlot>,
    elements: Option<(u32, u32)>,
    (table_base, minimum): (u32, Option<u32>),
    added: &mut NewSlots,
    index: FunctionIndex,
) -> Option<TableSlot> {
    if let Some(slot) = existing {
        return Some(slot);
    }
    // A module with no table gets one, its slots below `--table-base` null
    // as wasm-ld leaves them.
    let (base, count) = match (elements, minimum) {
        (Some(elements), _) => elements,
        (None, None) => (table_base, 0),
        (None, Some(min)) if min <= table_base => (table_base, 0),
        (None, Some(_)) => return None,
    };
    let at = added.place(index);
    Some(TableSlot(base.checked_add(count)?.checked_add(at as u32)?))
}

#[test]
fn new_slots_keep_the_order_of_first_use() {
    let mut slots = NewSlots::default();
    let places: Vec<_> = [7, 3, 7, 9, 3].map(|index| slots.place(FunctionIndex(index))).to_vec();
    assert_eq!(places, [0, 1, 0, 2, 1]);
    assert_eq!(slots.functions(), [7, 3, 9].map(FunctionIndex));
}
