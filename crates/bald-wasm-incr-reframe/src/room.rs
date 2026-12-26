//! An incremental final link keeps CODE and the zeros reserved after it
//! within one span. Reuse the image buffer when the span does not change.
use super::{NewOffset, OldOffset, Section, Span, inputs};
use anyhow::{Context as _, Result};
use bald_wasm_room::{FRAMING, NAME};

pub(super) fn replace(image: &mut [u8], code: &[u8]) -> Result<Option<(u64, Vec<Section>)>> {
    let sections = inputs(image)?;
    let Some(index) = sections.iter().position(|s| s.id == 10) else { return Ok(None) };
    let section = &sections[index];
    let room = sections.get(index + 1);
    let Some(room) = room.filter(|s| s.label.as_deref() == Some(NAME)) else { return Ok(None) };
    let end = section.payload.checked_add(code.len()).context("CODE end overflow")?;
    if section.payload - section.start != 6
        || end > room.end
        || room.end - end != FRAMING + bald_wasm_room::code_room(end - section.start)
        || sections[index + 1..].iter().any(|s| s.id == 10)
        || sections.iter().any(|s| s.label.as_ref().is_some_and(|n| n.starts_with("reloc.")))
    {
        return Ok(None);
    }
    let mut layout = Vec::with_capacity(sections.len());
    for (i, s) in sections.iter().enumerate() {
        let old = Span {
            start: OldOffset(s.start as u64),
            payload: OldOffset(s.payload as u64),
            end: OldOffset(s.end as u64),
        };
        let mut new =
            Span { start: NewOffset(old.start.0), payload: NewOffset(old.payload.0), end: NewOffset(old.end.0) };
        if i == index {
            new.end = NewOffset(end as u64);
        } else if i == index + 1 {
            new.start = NewOffset(end as u64);
            new.payload = NewOffset((end + 6) as u64);
        }
        layout.push(Section { old, new, code: s.id == 10 });
    }
    let (start, payload, limit) = (section.start, section.payload, room.end);
    let size = bald_wasm_room::padded(u32::try_from(code.len())?);
    let room = bald_wasm_room::close(Vec::new(), limit - end).context("no room for CODE header")?;
    image[start + 1..payload].copy_from_slice(&size);
    image[payload..end].copy_from_slice(code);
    image[end..end + FRAMING].copy_from_slice(&room);
    image[end + FRAMING..limit].fill(0);
    Ok(Some((payload as u64, layout)))
}
