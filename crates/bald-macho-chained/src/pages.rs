//! The chain of each page, written into the pointers themselves.

use bald_macho_chain_encoding::{
    Auth, DYLD_CHAINED_PTR_START_MULTI, DYLD_CHAINED_PTR_START_NONE, Fixup, FixupKind, ImportRecordId,
    PreparedFixupKind, SegmentSpan, Stride, Unfit, inline_bind_addend_fits, next_max, pack, pack_arm64e,
};
use std::fmt;

/// Why a segment's fixups cannot be chained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError {
    Pages(u64),
    Start(u64),
    Stride { at: u64, following: u64, stride: u64 },
    Straddles(u64),
    Far { next: u64, limit: u64 },
    Record,
    Outside(u64),
    Target(Unfit),
}

impl ChainError {
    /// Whether the input is at fault rather than the layout.
    pub fn unsupported(self) -> bool {
        matches!(self, Self::Pages(_) | Self::Start(_) | Self::Straddles(_) | Self::Far { .. } | Self::Target(_))
    }
}

impl fmt::Display for ChainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Pages(pages) => write!(f, "segment fixups span {pages} chained-fixup pages, exceeding u16"),
            Self::Start(first) => {
                write!(f, "chained-fixup page start {first:#x} collides with dyld's reserved values")
            }
            Self::Stride { at, following, stride } => write!(
                f,
                "chained fixups at {at:#x} and {following:#x} overlap or are not a multiple of {stride} bytes apart"
            ),
            Self::Straddles(offset) => write!(
                f,
                "chained fixup at {offset:#x} straddles a page boundary; \
                 stop packing structs containing pointers or link with -no_fixup_chains"
            ),
            Self::Far { next, limit } => {
                write!(f, "chained-fixup stride {next} exceeds the `next` field (limit {limit:#x})")
            }
            Self::Record => f.write_str("missing prepared chained-import record"),
            Self::Outside(offset) => write!(f, "fixup at {offset:#x} lies outside the image"),
            Self::Target(unfit) => unfit.fmt(f),
        }
    }
}

/// Write the chains of the pages of `span` and return where each starts, up
/// to the last page with a fixup. `fixups` are those in the segment, in
/// order of offset, and `records` their import records. `base` is added to
/// unauthenticated targets where they are `ABSOLUTE`.
pub fn chain_segment<const ABSOLUTE: bool>(
    image: &mut [u8],
    span: &SegmentSpan,
    fixups: &[Fixup],
    records: &[Option<ImportRecordId>],
    page_size: u64,
    arm64e: bool,
    base: u64,
) -> Result<Vec<u16>, ChainError> {
    let mut starts: Vec<u16> = Vec::new();
    // The current page, and the offset of its first byte in the segment.
    let mut k = 0;
    while k < fixups.len() {
        let within = fixups[k].offset - span.offset.0;
        let page = within / page_size;
        if page >= 0xffff {
            return Err(ChainError::Pages(page + 1));
        }
        let first = within % page_size;
        if first >= DYLD_CHAINED_PTR_START_MULTI as u64 {
            return Err(ChainError::Start(first));
        }
        // One entry per page through the last with a fixup, as lld writes:
        // the pages of a large zerofill tail need none.
        starts.resize(page as usize, DYLD_CHAINED_PTR_START_NONE);
        starts.push(first as u16);
        k = chain_page::<ABSOLUTE>(image, span, fixups, records, k, page_size - first, arm64e, base)?;
    }
    Ok(starts)
}

/// Write the chain that starts with fixup `k`, whose page has `left` bytes
/// from there on. Returns the first fixup past the page.
#[expect(clippy::too_many_arguments, reason = "one call, in the loop above")]
#[inline]
fn chain_page<const ABSOLUTE: bool>(
    image: &mut [u8],
    span: &SegmentSpan,
    fixups: &[Fixup],
    records: &[Option<ImportRecordId>],
    mut k: usize,
    left: u64,
    arm64e: bool,
    base: u64,
) -> Result<usize, ChainError> {
    let start = fixups[k].offset;
    loop {
        let fixup = &fixups[k];
        let next = strides(fixup.offset, fixups.get(k + 1), start, left, arm64e)?;
        let record = match records.get(k) {
            Some(&record) => record,
            None => None,
        };
        let word = word::<ABSOLUTE>(fixup, record, next, arm64e, base)?;
        store(image, span, fixup.offset, word)?;
        k += 1;
        if next == 0 {
            return Ok(k);
        }
    }
}

/// The strides from the fixup at `offset` to the following one ON THIS PAGE;
/// the last one in a page terminates the chain with 0.
#[inline]
fn strides(offset: u64, following: Option<&Fixup>, start: u64, left: u64, arm64e: bool) -> Result<u64, ChainError> {
    // The kernel applies the fixups of a page without the next one, and
    // kills a process whose chain reaches past it.
    if offset - start + 8 > left {
        return Err(ChainError::Straddles(offset));
    }
    let Some(following) = following else { return Ok(0) };
    if following.offset - start >= left {
        return Ok(0);
    }
    // `next` counts strides of 4 bytes in the plain 64-bit chains and 8 on
    // arm64e, where it is also a bit narrower to make room for the auth flag.
    let stride = if arm64e { 8 } else { 4 };
    let delta = following.offset - offset;
    if delta < 8 || !delta.is_multiple_of(stride) {
        return Err(ChainError::Stride { at: offset, following: following.offset, stride });
    }
    Ok(delta / stride)
}

/// Write a word at its place in the file, which differs from its runtime
/// offset after a segment with zerofill sections. A fixup site outside the
/// image means the layout and the relocation set disagree: refuse rather
/// than panic.
#[inline]
fn store(image: &mut [u8], span: &SegmentSpan, offset: u64, word: u64) -> Result<(), ChainError> {
    let Some(at) = (offset - span.offset.0).checked_add(span.file_offset.0) else {
        return Err(ChainError::Outside(offset));
    };
    let size = image.len() as u64;
    if at > size || size - at < 8 {
        return Err(ChainError::Outside(offset));
    }
    let at = at as usize;
    image[at..at + 8].copy_from_slice(&word.to_le_bytes());
    Ok(())
}

/// The word of one fixup, `next` strides before the following one.
#[inline]
fn word<const ABSOLUTE: bool>(
    fixup: &Fixup,
    record: Option<ImportRecordId>,
    next: u64,
    arm64e: bool,
    base: u64,
) -> Result<u64, ChainError> {
    let prepared = match fixup.kind {
        FixupKind::Rebase { target } => {
            let target = if ABSOLUTE && (!arm64e || fixup.auth.is_none()) {
                // An offset below the image's base has wrapped around.
                target.wrapping_add(base)
            } else {
                target
            };
            PreparedFixupKind::Rebase { target }
        }
        FixupKind::Bind { addend, .. } => {
            let Some(record) = record else { return Err(ChainError::Record) };
            let addend = if inline_bind_addend_fits(arm64e, fixup.auth, addend) { addend } else { 0 };
            PreparedFixupKind::Bind { record, addend }
        }
    };
    packed(prepared, fixup.auth, next, arm64e)
}

#[inline]
fn packed(kind: PreparedFixupKind, auth: Option<Auth>, next: u64, arm64e: bool) -> Result<u64, ChainError> {
    // `pack` shifts the stride into place unmasked, so an overflow must fail here.
    let packed = if arm64e {
        let Some(next) = Stride::checked(next) else { return Err(ChainError::Far { next, limit: next_max(true) }) };
        pack_arm64e(kind, auth, next)
    } else {
        let Some(next) = Stride::checked(next) else { return Err(ChainError::Far { next, limit: next_max(false) }) };
        pack(kind, next)
    };
    match packed {
        Ok(word) => Ok(word),
        Err(unfit) => Err(ChainError::Target(unfit)),
    }
}
