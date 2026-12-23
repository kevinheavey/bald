//! The opcode streams that tell dyld which pointers to slide, which to bind
//! to an import, and which to share with the other images, on releases
//! before chained fixups. The callers sort the pointers.

use bald_binary_write::{write_sleb128, write_uleb128};
use bald_macho_chain_encoding::Auth;
use bald_macho_ids::{DylibOrdinal, OutputSegmentId};
use bald_macho_types::{
    BIND_OPCODE_DO_BIND, BIND_OPCODE_DONE, BIND_OPCODE_SET_ADDEND_SLEB, BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB,
    BIND_OPCODE_SET_DYLIB_SPECIAL_IMM, BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB,
    BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM, BIND_OPCODE_SET_TYPE_IMM, BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION,
    BIND_SYMBOL_FLAGS_WEAK_IMPORT, BIND_TYPE_POINTER, REBASE_OPCODE_DO_REBASE_IMM_TIMES,
    REBASE_OPCODE_DO_REBASE_ULEB_TIMES, REBASE_OPCODE_DONE, REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB,
    REBASE_OPCODE_SET_TYPE_IMM, REBASE_TYPE_POINTER,
};

/// One pointer-sized location to rebase (slide by the load bias).
#[derive(Clone)]
pub struct Rebase {
    /// Output segment index (0-based, in load-command emission order).
    pub seg: OutputSegmentId,
    /// Offset of the pointer within that segment.
    pub seg_off: u64,
    /// arm64e: how dyld must sign the pointer it writes here.
    pub auth: Option<Auth>,
}

/// One imported symbol to bind at a pointer location.
#[derive(Clone)]
pub struct Bind {
    pub seg: OutputSegmentId,
    pub seg_off: u64,
    pub dylib_ordinal: DylibOrdinal,
    pub name: Vec<u8>,
    pub addend: i64,
    pub weak: bool,
    /// arm64e: how dyld must sign the bound pointer.
    pub auth: Option<Auth>,
}

/// One location holding a pointer to a weak definition that dyld must
/// re-resolve to the definition every loaded image agrees on (coalescing).
pub struct WeakBind {
    pub seg: OutputSegmentId,
    pub seg_off: u64,
    pub name: Vec<u8>,
    pub addend: i64,
    /// Chained arm64e weak lookups must retain the pointer's signing scheme.
    pub auth: Option<Auth>,
}

/// What the opcodes cannot name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unencodable {
    /// A segment after the first 16.
    Segment(u8),
    /// A special library below -15.
    Library(i64),
}

/// `opcode` with segment `seg` in its four low bits, and the offset there.
#[inline]
fn put_place(out: &mut Vec<u8>, opcode: u8, seg: OutputSegmentId, offset: u64) -> Result<(), Unencodable> {
    let segment = seg.raw();
    if segment > 15 {
        return Err(Unencodable::Segment(segment));
    }
    out.push(opcode | segment);
    write_uleb128(out, offset);
    Ok(())
}

/// Rebase `count` pointers one after another.
#[inline]
fn put_run(out: &mut Vec<u8>, count: u64) {
    if count <= 15 {
        out.push(REBASE_OPCODE_DO_REBASE_IMM_TIMES | count as u8);
    } else {
        out.push(REBASE_OPCODE_DO_REBASE_ULEB_TIMES);
        write_uleb128(out, count);
    }
}

/// End a run of `count` pointers and go to `rebase`, which starts the next.
#[inline]
fn put_next_run(out: &mut Vec<u8>, count: u64, rebase: &Rebase) -> Result<(), Unencodable> {
    let segment = rebase.seg.raw();
    if count > 15 || segment > 15 {
        put_run(out, count);
        return put_place(out, REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB, rebase.seg, rebase.seg_off);
    }
    // One append for both opcodes: most runs are short.
    out.extend_from_slice(&[
        REBASE_OPCODE_DO_REBASE_IMM_TIMES | count as u8,
        REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB | segment,
    ]);
    write_uleb128(out, rebase.seg_off);
    Ok(())
}

/// Zeros up to a multiple of eight bytes.
fn pad(out: &mut Vec<u8>) {
    out.resize(out.len().next_multiple_of(8), 0);
}

/// Append the opcodes that rebase `first` and then `rest`, pointers of
/// `stride` bytes. Neighbors in one segment share an opcode.
pub fn put_rebases(out: &mut Vec<u8>, first: &Rebase, rest: &[Rebase], stride: u64) -> Result<(), Unencodable> {
    out.push(REBASE_OPCODE_SET_TYPE_IMM | REBASE_TYPE_POINTER);
    put_place(out, REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB, first.seg, first.seg_off)?;
    let mut segment = first.seg.raw();
    let mut next = first.seg_off + stride;
    let mut pending = 1;
    for rebase in rest {
        if rebase.seg.raw() != segment || rebase.seg_off != next {
            put_next_run(out, pending, rebase)?;
            segment = rebase.seg.raw();
            next = rebase.seg_off;
            pending = 0;
        }
        pending += 1;
        next += stride;
    }
    put_run(out, pending);
    out.push(REBASE_OPCODE_DONE);
    pad(out);
    Ok(())
}

fn put_symbol(out: &mut Vec<u8>, name: &[u8], flags: u8) {
    out.push(BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM | flags);
    out.extend_from_slice(name);
    out.push(0);
}

fn put_library(out: &mut Vec<u8>, ordinal: i64) -> Result<(), Unencodable> {
    if ordinal >= 0 {
        out.push(BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB);
        write_uleb128(out, ordinal as u64);
    } else if ordinal >= -15 {
        out.push(BIND_OPCODE_SET_DYLIB_SPECIAL_IMM | (ordinal as u8 & 15));
    } else {
        return Err(Unencodable::Library(ordinal));
    }
    Ok(())
}

/// Bind the pointer at a place with the symbol that was set, plus `addend`.
/// `old` is the addend that was set before.
#[inline]
fn put_pointer(out: &mut Vec<u8>, seg: OutputSegmentId, offset: u64, old: i64, addend: i64) -> Result<(), Unencodable> {
    if addend != old {
        out.push(BIND_OPCODE_SET_ADDEND_SLEB);
        write_sleb128(out, addend);
    }
    put_place(out, BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB, seg, offset)?;
    out.push(BIND_OPCODE_DO_BIND);
    Ok(())
}

/// Append the opcodes that bind each pointer when the image is loaded.
pub fn put_binds(out: &mut Vec<u8>, binds: &[Bind]) -> Result<(), Unencodable> {
    out.push(BIND_OPCODE_SET_TYPE_IMM | BIND_TYPE_POINTER);
    let mut library = None;
    let mut addend = 0;
    for pointer in binds {
        let ordinal = pointer.dylib_ordinal.raw();
        if library != Some(ordinal) {
            put_library(out, ordinal)?;
            library = Some(ordinal);
        }
        put_symbol(out, &pointer.name, if pointer.weak { BIND_SYMBOL_FLAGS_WEAK_IMPORT } else { 0 });
        put_pointer(out, pointer.seg, pointer.seg_off, addend, pointer.addend)?;
        addend = pointer.addend;
    }
    out.push(BIND_OPCODE_DONE);
    pad(out);
    Ok(())
}

/// Name `strong[i]`, which this image defines for all images.
fn put_strong(out: &mut Vec<u8>, strong: &[&[u8]], i: usize) {
    put_symbol(out, strong[i], BIND_SYMBOL_FLAGS_NON_WEAK_DEFINITION);
}

fn strong_precedes(strong: &[&[u8]], i: usize, name: &[u8]) -> bool {
    i < strong.len() && strong[i] < name
}

/// Name the definitions from `strong[next]` on that come before `name`.
fn put_strong_before(out: &mut Vec<u8>, strong: &[&[u8]], mut next: usize, name: &[u8]) -> usize {
    while strong_precedes(strong, next, name) {
        put_strong(out, strong, next);
        next += 1;
    }
    next
}

fn strong_is(strong: &[&[u8]], i: usize, name: &[u8]) -> bool {
    i < strong.len() && strong[i] == name
}

/// Whether the pointer before `binds[i]` has another name.
fn starts_name(binds: &[WeakBind], i: usize) -> bool {
    if i == 0 {
        return true;
    }
    let (before, name): (&[u8], &[u8]) = (&binds[i - 1].name, &binds[i].name);
    before != name
}

/// Set the name of `binds[i]`, after the definitions with earlier names.
/// `next` is the first definition not yet named, and the result the same.
fn put_weak_name(out: &mut Vec<u8>, binds: &[WeakBind], i: usize, strong: &[&[u8]], next: usize) -> usize {
    let next = put_strong_before(out, strong, next, &binds[i].name);
    if !starts_name(binds, i) {
        return next;
    }
    if strong_is(strong, next, &binds[i].name) {
        put_strong(out, strong, next);
        return next + 1;
    }
    put_symbol(out, &binds[i].name, 0);
    next
}

/// Append the opcodes for the pointers whose value all images share, and for
/// the names in `strong` that this image defines for all of them. Both are
/// sorted by name, because dyld merges the streams of all images.
pub fn put_weak_binds(out: &mut Vec<u8>, binds: &[WeakBind], strong: &[&[u8]]) -> Result<(), Unencodable> {
    if !binds.is_empty() {
        out.push(BIND_OPCODE_SET_TYPE_IMM | BIND_TYPE_POINTER);
    }
    let mut next = 0;
    let mut addend = 0;
    for i in 0..binds.len() {
        next = put_weak_name(out, binds, i, strong, next);
        let pointer = &binds[i];
        put_pointer(out, pointer.seg, pointer.seg_off, addend, pointer.addend)?;
        addend = pointer.addend;
    }
    while next < strong.len() {
        put_strong(out, strong, next);
        next += 1;
    }
    out.push(BIND_OPCODE_DONE);
    pad(out);
    Ok(())
}
