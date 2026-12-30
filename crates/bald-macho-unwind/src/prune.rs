//! Which records of an input's `__eh_frame` stay, and the section with only those.

use bald_binary_read::endian::Endian;
use bald_binary_read::read_u32_le;
use bald_eh_frame_read::{Entry, Format};

/// A record of `__eh_frame`.
#[derive(Clone, Copy)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub is_cie: bool,
}

/// The records of a section, in order. Zeros between two records go with what is around them. None if
/// there are no records, or one that a linker does not know.
pub fn spans(bytes: &[u8]) -> Option<Vec<Span>> {
    let mut spans = Vec::new();
    for entry in bald_eh_frame_read::records(bytes, Endian::Little) {
        let record = match entry {
            Ok(Entry::Terminator { .. }) => continue,
            Ok(Entry::Record(record)) if record.format() == Format::Dwarf32 => record,
            _ => return None,
        };
        spans.push(Span { start: record.offset(), end: record.end(), is_cie: record.is_cie() });
    }
    if spans.is_empty() { None } else { Some(spans) }
}

/// The record that starts at `start`.
pub fn starts_at(spans: &[Span], start: usize) -> Option<usize> {
    spans.binary_search_by_key(&start, |span| span.start).ok()
}

/// The CIE of the FDE `span`, if it is a CIE.
fn cie_of(bytes: &[u8], spans: &[Span], span: Span) -> Option<usize> {
    let field = span.start + 4;
    let back = read_u32_le(bytes, field)?;
    let cie = starts_at(spans, field.checked_sub(back as usize)?)?;
    spans[cie].is_cie.then_some(cie)
}

/// Keep the CIE of each FDE in `keep`. False if one has none: a later reader reports that.
pub fn keep_cies(bytes: &[u8], spans: &[Span], keep: &mut [bool]) -> bool {
    for k in 0..spans.len() {
        let span = spans[k];
        if span.is_cie || !keep[k] {
            continue;
        }
        let Some(cie) = cie_of(bytes, spans, span) else {
            return false;
        };
        keep[cie] = true;
    }
    true
}

/// The records in `keep`, one after another, and where each goes. One that is left out gets the place of the next.
pub fn pack(bytes: &[u8], spans: &[Span], keep: &[bool]) -> (Vec<u8>, Vec<usize>) {
    let mut out = Vec::with_capacity(bytes.len());
    let mut moved = Vec::with_capacity(spans.len());
    for k in 0..spans.len() {
        moved.push(out.len());
        if keep[k] {
            out.extend_from_slice(&bytes[spans[k].start..spans[k].end]);
        }
    }
    (out, moved)
}

/// Fill `out` up to a multiple of `align` with zeros in its last record, which starts at `last`.
///
/// Layout padding after the section would read as a zero-length terminator and
/// hide what follows. Zeros at the end of a record are `DW_CFA_nop`, as assemblers add them.
pub fn grow(out: &mut Vec<u8>, last: usize, align: usize) {
    let pad = (align - out.len() % align) % align;
    if pad != 0 {
        let Some(length) = read_u32_le(out, last) else { return };
        out[last..last + 4].copy_from_slice(&(length + pad as u32).to_le_bytes());
        out.resize(out.len() + pad, 0);
    }
}

/// Write the distance of each FDE in `keep` to its CIE, now that the records are where `moved` says.
pub fn repoint(bytes: &[u8], spans: &[Span], keep: &[bool], moved: &[usize], out: &mut [u8]) {
    for k in 0..spans.len() {
        let span = spans[k];
        if span.is_cie || !keep[k] {
            continue;
        }
        if let Some(cie) = cie_of(bytes, spans, span) {
            let field = moved[k] + 4;
            out[field..field + 4].copy_from_slice(&((field - moved[cie]) as u32).to_le_bytes());
        }
    }
}
