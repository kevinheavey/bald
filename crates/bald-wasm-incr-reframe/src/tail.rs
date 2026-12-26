//! Grow or shrink a run of final CODE bodies into the following reserved
//! space. When every offset target precedes the edit and no such field
//! lives in CODE, the other sections and the offset table stay in place.
use bald_wasm_binary::binary::{uint, uint_len};
use bald_wasm_incr_state::offsets::Encoded;
use bald_wasm_room::{FRAMING, NAME, Section};
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom};

pub fn uleb(bytes: &[u8], at: &mut usize) -> Result<usize, String> {
    let mut value = 0u64;
    for shift in (0..35).step_by(7) {
        let byte = *bytes.get(*at).ok_or("truncated Wasm framing")?;
        *at += 1;
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return usize::try_from(value).map_err(|_| "Wasm size overflow".into());
        }
    }
    Err("invalid Wasm framing".into())
}

pub struct Plan {
    /// Old body start, new start and length, in output order.
    moved: Vec<(u64, u64, u64)>,
    /// CODE's padded size and its replacement suffix, including the
    /// reserved section's new header.
    pub writes: [(u64, Vec<u8>); 2],
}

impl Plan {
    /// New location and span, for a body at or after the first edit.
    pub fn moved(&self, old: u64) -> Option<(u64, u64)> {
        if old < self.moved.first()?.0 {
            return None;
        }
        let i = self.moved.binary_search_by_key(&old, |row| row.0).ok()?;
        let (_, new, len) = self.moved[i];
        Some((new, len))
    }
}

/// Read just the section headers, checking the same custom names as a
/// full reflow. Fall back for long names and unfamiliar layouts.
fn locate(file: &mut (impl Read + Seek), size: usize, known: impl Fn(&[u8]) -> bool) -> Option<(Section, usize)> {
    let mut buffer = [0; 256];
    file.rewind().ok()?;
    file.read_exact(&mut buffer[..8]).ok()?;
    if &buffer[..8] != b"\0asm\x01\0\0\0" {
        return None;
    }
    let mut code: Option<Section> = None;
    let mut limit = None;
    let mut start = 8;
    while start < size {
        let n = (size - start).min(buffer.len());
        let header = &mut buffer[..n];
        file.seek(SeekFrom::Start(start as u64)).ok()?;
        file.read_exact(header).ok()?;
        let mut at = 1;
        let length = uleb(header, &mut at).ok()?;
        let payload = start.checked_add(at)?;
        let end = payload.checked_add(length).filter(|&n| n <= size)?;
        if header[0] == 10 {
            if code.is_some() || at != 6 || header[1..6] != bald_wasm_room::padded(u32::try_from(length).ok()?) {
                return None;
            }
            code = Some(Section { id: 10, start, payload, end });
        } else if header[0] == 0 {
            let bytes = &header[..n.min(end - start)];
            let len = uleb(bytes, &mut at).ok()?;
            let name = bytes.get(at..at.checked_add(len)?)?;
            if !known(name) || name.starts_with(b"reloc.") || std::str::from_utf8(name).is_err() {
                return None;
            }
            if code.is_some_and(|s| s.end == start) && name == NAME.as_bytes() {
                let framing = bald_wasm_room::close(Vec::new(), end - start)?;
                if bytes.starts_with(&framing) {
                    limit = Some(end);
                }
            }
        }
        start = end;
    }
    Some((code?, limit?))
}

/// Check the count and every length prefix leading up to the edit.
/// Unchanged bodies need no bytes beyond those that shared a read with
/// a length. Read the rest of CODE once the first body is located.
fn suffix(file: &mut (impl Read + Seek), code: Section, first: usize) -> Option<(usize, u32, Vec<u8>)> {
    let size = code.end - code.payload;
    let mut data = vec![0; size.min(128 << 10)];
    let mut base = code.payload;
    file.seek(SeekFrom::Start(base as u64)).ok()?;
    file.read_exact(&mut data).ok()?;
    let mut at = 0;
    let count = u32::try_from(uleb(&data, &mut at).ok()?).ok()?;
    if count as usize > size - at || (at != uint_len(count) && data[..at] != bald_wasm_room::padded(count)) {
        return None;
    }
    for skipped in 0..count {
        // A length occupies at most five bytes. Refill at its start if
        // it could cross the window, or the previous body ran past it.
        if data.len().saturating_sub(at) < 5 && base + data.len() < code.end {
            base += at;
            data.truncate(code.end - base);
            file.seek(SeekFrom::Start(base as u64)).ok()?;
            file.read_exact(&mut data).ok()?;
            at = 0;
        }
        let prefix = at;
        let len = uleb(&data, &mut at).ok()?;
        if base + at == first {
            let start = base + prefix;
            let remaining = count - skipped;
            if remaining as usize > code.end - start {
                return None;
            }
            let ready = data.len() - prefix;
            data.copy_within(prefix.., 0);
            data.resize(code.end - start, 0);
            file.read_exact(&mut data[ready..]).ok()?;
            return Some((start, remaining, data));
        }
        if at - prefix != uint_len(u32::try_from(len).ok()?) {
            return None;
        }
        at = at.checked_add(len)?;
        // The next length must start strictly before the edited body.
        if at >= first - base {
            return None;
        }
    }
    None
}

/// Only for a final incremental link with no map, emitted relocation
/// tables, fixed offsets or changed mapped addends. Check all old body
/// boundaries before accepting the changes, including in the kept prefix.
pub fn plan(
    file: &mut (impl Read + Seek),
    size: u64,
    bodies: &BTreeMap<u64, Vec<u8>>,
    offsets: Encoded<'_>,
    known: impl Fn(&[u8]) -> bool,
) -> Option<Plan> {
    let first = *bodies.first_key_value()?.0;
    if offsets.last_body().is_some_and(|target| target >= first) {
        return None;
    }
    let (code, limit) = locate(file, usize::try_from(size).ok()?, known)?;
    if !(code.payload as u64..code.end as u64).contains(&first)
        || !offsets.fields_outside(code.start as u64..limit as u64)
    {
        return None;
    }
    let (start, count, data) = suffix(file, code, first as usize)?;
    let mut at = 0;
    let mut moved = Vec::with_capacity(count as usize);
    let mut edits = bodies.iter().peekable();
    let mut tail = Vec::with_capacity(data.len());
    for _ in 0..count {
        let len = uleb(&data, &mut at).ok()?;
        let old = (start + at) as u64;
        let bytes = data.get(at..at.checked_add(len)?)?;
        at += len;
        let body = match edits.next_if(|&(&position, _)| position == old) {
            Some((_, body)) => body.as_slice(),
            None => bytes,
        };
        uint(&mut tail, u32::try_from(body.len()).ok()?);
        moved.push((old, start.checked_add(tail.len())? as u64, body.len() as u64));
        tail.extend_from_slice(body);
    }
    if at != data.len() || edits.next().is_some() {
        return None;
    }
    let end = start.checked_add(tail.len())?;
    if limit.checked_sub(end)? != FRAMING + bald_wasm_room::code_room(end - code.start) {
        return None;
    }
    let size = bald_wasm_room::padded(u32::try_from(end - code.payload).ok()?);
    let mut tail = bald_wasm_room::close(tail, limit - start)?;
    // The old room is zero after its header. Clear only what the old
    // bodies and header vacate when CODE shrinks.
    if end < code.end {
        tail.resize(code.end + FRAMING - start, 0);
    }
    Some(Plan { moved, writes: [((code.start + 1) as u64, size.to_vec()), (start as u64, tail)] })
}
