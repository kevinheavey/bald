//! Room in an `--incremental` WebAssembly image for a re-placing patch to
//! grow into without moving what follows.
//!
//! A re-placing patch appends function bodies to CODE, data segments to
//! DATA and contributions to the debug sections, and rewrites the small
//! sections before CODE. Each of those is followed by a custom section named
//! [`NAME`] holding zeros, which shrinks by what the section before it grows:
//! nothing after it moves. Their size and count fields are padded to five
//! bytes, as LEB128 allows, so that growth never lengthens a header; CODE's
//! function count is not, as code offsets count from it.

use bald_failure::Failure;

pub const NAME: &str = "bald.room";

/// A section of an image: its id, and where it starts, its payload starts
/// and it ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Section {
    pub id: u8,
    pub start: usize,
    pub payload: usize,
    pub end: usize,
}

/// The unsigned LEB128 at `*at`, advancing past it; `None` when truncated
/// or wider than 64 bits.
pub fn uleb(bytes: &[u8], at: &mut usize) -> Option<u64> {
    let (mut value, mut shift) = (0u64, 0);
    loop {
        let byte = *bytes.get(*at)?;
        *at += 1;
        if shift == 63 && byte > 1 {
            return None;
        }
        value |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Some(value);
        }
        shift += 7;
    }
}

/// `value` as a five-byte LEB128.
pub fn padded(value: u32) -> [u8; 5] {
    let mut out = [0u8; 5];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = ((value >> (7 * i)) & 0x7f) as u8 | if i < 4 { 0x80 } else { 0 };
    }
    out
}

/// The sections of `image`, or `None` if it is not a WebAssembly module.
pub fn sections(image: &[u8]) -> Option<Vec<Section>> {
    if image.get(..8)? != b"\0asm\x01\0\0\0" {
        return None;
    }
    let mut at = 8;
    let mut out = Vec::new();
    while at < image.len() {
        let start = at;
        let id = *image.get(at)?;
        at += 1;
        let size = usize::try_from(uleb(image, &mut at)?).ok()?;
        let payload = at;
        let end = payload.checked_add(size).filter(|&end| end <= image.len())?;
        out.push(Section { id, start, payload, end });
        at = end;
    }
    Some(out)
}

/// The name of custom section `section` of `image`, and where its contents
/// after the name start.
pub fn custom_name(image: &[u8], section: Section) -> Option<(&[u8], usize)> {
    let payload = image.get(section.payload..section.end)?;
    let mut at = 0;
    let len = uleb(payload, &mut at)?;
    take_name(payload, section.payload, at, len)
}

// The bounds depend only on the element count. The Lean proof
// treats the payload length, cursor and declared size independently.
#[inline(always)]
fn take_name<T>(payload: &[T], base: usize, at: usize, len: u64) -> Option<(&[T], usize)> {
    let end = at.checked_add(usize::try_from(len).ok()?)?;
    Some((payload.get(at..end)?, base + end))
}

/// How much room follows a section of `size` payload bytes: debug sections
/// that a patch appends whole contributions to get half again; CODE, DATA
/// and the rest a quarter, and the small sections before CODE (`prefix`)
/// twice what they hold.
fn room(kind: Kind, size: usize) -> usize {
    let size = size.min(u32::MAX as usize / 4);
    match kind {
        Kind::Prefix => (2 * size).max(4 << 10),
        Kind::Appended => size / 2 + (64 << 10),
        Kind::Grown => size / 4 + (64 << 10),
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Prefix,
    /// A debug section a patch appends to (all but `.debug_info` and `.debug_str`).
    Appended,
    Grown,
}

/// The bytes a room section's framing takes: id, padded size, name.
pub const FRAMING: usize = 1 + 5 + 1 + NAME.len();

/// `tail`, appended after a section whose room is `room` bytes, followed by
/// the room that is left; `None` where the tail does not fit.
pub fn close(mut tail: Vec<u8>, room: usize) -> Option<Vec<u8>> {
    let left = room.checked_sub(tail.len() + FRAMING)?;
    tail.push(0);
    tail.extend(padded((1 + NAME.len() + left) as u32));
    tail.push(NAME.len() as u8);
    tail.extend(NAME.as_bytes());
    Some(tail)
}

/// The bytes CODE and the room after it take together, for a CODE section of
/// `len` bytes (its framing included): a quarter more and 64 KiB, rounded up
/// to a step of quarter powers of two. A patch that grows CODE within a
/// step leaves what follows where it was, as a full link of its objects does.
fn code_span(len: usize) -> usize {
    checked_span(len).expect("CODE room overflow")
}

fn checked_span(len: usize) -> Option<usize> {
    let wanted = len.checked_add(len / 4)?.checked_add(64 << 10)?;
    let power = wanted.checked_next_power_of_two()? / 2;
    (4..=8).map(|quarters| power / 4 * quarters).find(|&span| span >= wanted)
}

/// Start of static data after applying the configured base and stack order.
///
/// Nothing that a program can point to may be at address zero, which is null. An empty stack
/// doesn't keep that address free, so data then starts at the next aligned one if `addressed`
/// says that something needs an address. A module without data needs no memory.
pub fn data_start(global_base: Option<u64>, stack_first: Option<u64>, addressed: impl FnOnce() -> bool) -> u64 {
    match global_base.or(stack_first).unwrap_or(1024) {
        0 if global_base.is_none() && addressed() => 16,
        start => start,
    }
}

/// A stack-first image with room for later segments publishes the heap
/// boundary as `__data_end`. The patch cursor still starts at `occupied`.
#[inline(always)]
pub fn published_data_end(occupied: u64, heap_base: u64, reserves_room: bool) -> u64 {
    if reserves_room { heap_base } else { occupied }
}

/// Occupied memory and the fixed heap boundary recorded by the full link.
/// The default is an image without any room for new data.
///
/// ```compile_fail,E0616
/// let mut extent = bald_wasm_room::DataExtent::default();
/// extent.occupied = 1;
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DataExtent {
    occupied: u64,
    reserved: u64,
}

impl DataExtent {
    /// Round the heap boundary up to a quarter-power step and align to 16.
    /// Room is spare: it stops at `limit` (`Options::room_limit`), where the
    /// memory the image may ask for ends, whatever its data leaves of it.
    pub fn for_image(start: u64, occupied: u64, limit: u64) -> Option<Self> {
        let span = checked_span(usize::try_from(occupied.saturating_sub(start)).ok()?)?;
        let reserved = start.checked_add(span as u64)?.checked_next_multiple_of(16)?;
        Self::restore(occupied, reserved.min(limit & !15).max(occupied))
    }

    pub fn restore(occupied: u64, reserved: u64) -> Option<Self> {
        (occupied <= reserved).then_some(Self { occupied, reserved })
    }

    pub fn occupied(self) -> u64 {
        self.occupied
    }
    pub fn reserved(self) -> u64 {
        self.reserved
    }

    /// Place one segment without growing the reservation. A failed placement
    /// leaves the next free address unchanged.
    #[inline]
    pub fn reserve_aligned(&mut self, alignment_power: u32, size: u64) -> Option<u64> {
        let mask = 1u64.checked_shl(alignment_power)? - 1;
        let start = self.occupied.checked_add(mask)? & !mask;
        // Check the remaining capacity before adding, even at u64::MAX.
        if size > self.reserved.checked_sub(start)? {
            return None;
        }
        self.occupied = start + size;
        Some(start)
    }
}

#[test]
fn reservations_are_atomic_even_at_the_address_limit() {
    assert_eq!(std::mem::size_of::<DataExtent>(), 16);
    assert_eq!(DataExtent::restore(0, 0), Some(DataExtent::default()));
    assert_eq!(DataExtent::restore(1, 0), None);
    let last = u64::from(u32::MAX);
    assert_eq!(DataExtent::for_image(0, u64::MAX, u64::MAX), None);
    assert_eq!(DataExtent::for_image(u64::MAX, u64::MAX, u64::MAX), None);
    let top = DataExtent::for_image(0xffff_0000, 0xffff_0010, last).unwrap();
    assert_eq!((top.occupied(), top.reserved()), (0xffff_0010, 0xffff_fff0));
    let full = DataExtent::for_image(0xffff_fff0, 0xffff_fffe, last).unwrap();
    assert_eq!(full.reserved(), 0xffff_fffe);
    // A 64-bit image's room stops at its limit too.
    let wide = DataExtent::for_image(0x3_ffff_0000, 0x3_ffff_0010, (1 << 34) - 1).unwrap();
    assert_eq!(wide.reserved(), 0x3_ffff_fff0);
    let mut room = DataExtent::restore(3, 12).unwrap();
    assert_eq!(room.reserve_aligned(64, 0), None);
    assert_eq!(room.reserve_aligned(3, 5), None);
    assert_eq!(room.occupied(), 3);
    assert_eq!(room.reserve_aligned(3, 0), Some(8));
    assert_eq!(room.reserve_aligned(0, 4), Some(8));
    assert_eq!(room.reserve_aligned(0, 1), None);
    assert_eq!(room.occupied(), 12);
    let mut last = DataExtent::restore(u64::MAX - 1, u64::MAX).unwrap();
    assert_eq!(last.reserve_aligned(2, 0), None);
    assert_eq!(last.reserve_aligned(0, 2), None);
    assert_eq!(last.reserve_aligned(0, 1), Some(u64::MAX - 1));
}

/// The zeros in the room after a CODE section of `len` bytes.
pub fn code_room(len: usize) -> usize {
    code_span(len) - len - FRAMING
}

/// Append a room section with `size` zeros, or `None` if a module cannot hold it.
fn push_room(out: &mut Vec<u8>, size: usize) -> Result<(), Failure> {
    // The section's payload: the name, then zeros; its size padded too.
    let contents =
        u32::try_from(size.checked_add(1 + NAME.len()).ok_or(Failure::DoesNotFit)?).map_err(|_| Failure::DoesNotFit)?;
    out.push(0);
    out.extend(padded(contents));
    out.push(NAME.len() as u8);
    out.extend(NAME.as_bytes());
    let end = out.len().checked_add(size).ok_or(Failure::DoesNotFit)?;
    out.resize(end, 0);
    Ok(())
}

/// Copy section `s` with its size field, and for DATA the count that
/// starts the payload, padded to five bytes.
fn push_padded<const COUNTED: bool>(out: &mut Vec<u8>, image: &[u8], s: Section) -> Result<(), Failure> {
    let mut body = s.payload;
    let count = if COUNTED {
        Some(u32::try_from(uleb(image, &mut body).ok_or(Failure::DoesNotFit)?).map_err(|_| Failure::DoesNotFit)?)
    } else {
        None
    };
    let rest = image.get(body..s.end).ok_or(Failure::DoesNotFit)?;
    let size = rest.len() + const { if COUNTED { 5 } else { 0 } };
    out.push(s.id);
    out.extend(padded(u32::try_from(size).map_err(|_| Failure::DoesNotFit)?));
    if let Some(count) = count {
        out.extend(padded(count));
    }
    out.extend_from_slice(rest);
    Ok(())
}

/// Copy section `s` of `image`, with room after it if a patch can grow it.
/// Without data the code is `bare`.
fn grow(out: &mut Vec<u8>, image: &[u8], s: Section, bare: bool) -> Result<(), Failure> {
    match s.id {
        10 => {
            // CODE's count stays as it is: debug info and other code
            // offsets count from the payload's start, the count included.
            let before = out.len();
            push_padded::<false>(out, image, s)?;
            let spare = code_room(out.len() - before);
            push_room(out, spare)?;
            // A module with no data gets an empty DATA, for a patch to
            // add segments to.
            if bare {
                out.push(11);
                out.extend(padded(5));
                out.extend(padded(0));
                push_room(out, room(Kind::Grown, 5))?;
            }
        }
        11 => {
            push_padded::<true>(out, image, s)?;
            push_room(out, room(Kind::Grown, s.end - s.payload))?;
        }
        0 => {
            let name = custom_name(image, s).ok_or(Failure::DoesNotFit)?.0;
            let kind = if name == b".debug_info" || name == b".debug_str" {
                Some(Kind::Grown)
            } else if name.starts_with(b".debug_") {
                Some(Kind::Appended)
            } else {
                None
            };
            if let Some(kind) = kind {
                push_padded::<false>(out, image, s)?;
                push_room(out, room(kind, s.end - s.payload))?;
            } else {
                out.extend_from_slice(&image[s.start..s.end]);
            }
        }
        _ => out.extend_from_slice(&image[s.start..s.end]),
    }
    Ok(())
}

/// The size from which an image gets no room: making it takes a second copy
/// of the image in memory.
pub const LARGE: usize = 512 << 20;

/// `image` with room after the sections a re-placing patch grows, or `None`
/// if it is not an image this lays out (a [`LARGE`] one, one that already
/// has room, or one whose sections do not fit five-byte sizes).
pub fn reserve(image: &[u8]) -> Option<Vec<u8>> {
    if image.len() >= LARGE {
        return None;
    }
    let sections = sections(image)?;
    let is_room = |s: &Section| s.id == 0 && custom_name(image, *s).is_some_and(|(name, _)| name == NAME.as_bytes());
    if sections.iter().any(is_room) {
        return None;
    }
    let code = sections.iter().position(|s| s.id == 10)?;
    let room_total: usize = sections.iter().map(|s| s.end - s.start).sum::<usize>() / 2;
    let mut out = Vec::with_capacity(image.len() + room_total + (1 << 20));
    out.extend_from_slice(&image[..8]);
    let prefix = sections[code].start - 8;
    let bare = !sections.iter().any(|s| s.id == 11);
    for (i, &s) in sections.iter().enumerate() {
        if i == code {
            push_room(&mut out, room(Kind::Prefix, prefix)).ok()?;
        }
        grow(&mut out, image, s, bare).ok()?;
    }
    u32::try_from(out.len()).ok()?;
    Some(out)
}

#[cfg(test)]
mod tests;

#[test]
fn custom_names_cannot_consume_following_sections() {
    for payload in [&[1][..], &[0x80][..], &[2, b'a'][..]] {
        let image = [b"\0asm\x01\0\0\0".as_slice(), &[0, payload.len() as u8], payload, &[1, 0]].concat();
        let section = sections(&image).unwrap()[0];
        assert_eq!(custom_name(&image, section), None);
    }
    let image = b"\0asm\x01\0\0\0\0\x02\x01a\x01\0";
    let section = sections(image).unwrap()[0];
    assert_eq!(custom_name(image, section), Some((b"a".as_slice(), section.end)));
}

#[test]
fn last_leb_byte_cannot_discard_significant_bits() {
    let mut bytes = [0xff; 10];
    bytes[9] = 1;
    assert_eq!(uleb(&bytes, &mut 0), Some(u64::MAX));
    bytes = [0x80; 10];
    bytes[9] = 2;
    let section = Section { id: 0, start: 0, payload: 0, end: 10 };
    assert_eq!(custom_name(&bytes, section), None);
    bytes[9] = 0;
    assert_eq!(custom_name(&bytes, section), Some((&[][..], 10)));
    assert_eq!(uleb(&padded(17), &mut 0), Some(17));
}

#[test]
fn data_base_precedes_stack_and_reserved_end_includes_growth() {
    for addressed in [false, true] {
        let start = |base, stack| data_start(base, stack, || addressed);
        assert_eq!(start(None, None), 1024);
        assert_eq!(start(None, Some(8192)), 8192);
        assert_eq!(start(None, Some(16)), 16);
        assert_eq!(start(Some(0), Some(8192)), 0);
        assert_eq!(start(Some(8), Some(0)), 8);
        assert_eq!(start(None, Some(0)), if addressed { 16 } else { 0 });
    }
    let extent = DataExtent::for_image(1024, 1025, u64::MAX).unwrap();
    assert_eq!(extent.occupied, 1025);
    assert!(extent.reserved > extent.occupied);
    assert!(extent.reserved.is_multiple_of(16));
}
