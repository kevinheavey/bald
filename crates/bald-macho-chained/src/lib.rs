//! `LC_DYLD_CHAINED_FIXUPS`, the modern replacement for the `LC_DYLD_INFO`
//! rebase/bind opcode streams.
//!
//! The classic scheme ships a bytecode program in __LINKEDIT telling dyld
//! where to write. Chained fixups instead put the information **in the data
//! itself**: every fixed-up pointer slot holds a packed record carrying either
//! a rebase target or an import ordinal, plus a `next` field giving the
//! distance to the following fixup in the same page. dyld walks one chain per
//! page. __LINKEDIT then only has to say where each chain starts.
//!
//! Layout of the blob (all offsets relative to its own start):
//!
//! ```text
//!   dyld_chained_fixups_header
//!   dyld_chained_starts_in_image      { seg_count, seg_info_offset[seg_count] }
//!     dyld_chained_starts_in_segment  { .., page_size, pointer_format, .., page_start[] }
//!   dyld_chained_import[]             { lib_ordinal:8, weak:1, name_offset:23 }
//!   symbol strings
//! ```
//!
//! Verified field-by-field against an `ld64` binary: header
//! `version=0, import_fmt=1, sym_fmt=0`, `pointer_format=6`
//! (`DYLD_CHAINED_PTR_64_OFFSET`), `page_size=0x4000` on arm64, and a
//! `seg_info_offset` of 0 for segments with no fixups.

use bald_macho_chain_encoding::error::PlanError;
use bald_macho_chain_encoding::table::write_table;
use bald_macho_chain_encoding::{
    Diagnostic, DiagnosticResult, Encoding, Fixup, Import, SegmentSpan, invariant, unsupported,
};

mod pages;
mod plan;

/// Write the chain into the image and build the __LINKEDIT blob.
///
/// `image` is the whole output; each fixup's slot is overwritten with its
/// packed record, so this must run AFTER every other writer has had its say —
/// the packed value replaces whatever address was there.
pub fn build(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &mut [Fixup],
    imports: &[Import],
    page_size: u64,
    // arm64e needs its own pointer format and packing; everything else uses
    // DYLD_CHAINED_PTR_64_OFFSET.
    arm64e: bool,
) -> DiagnosticResult<Vec<u8>> {
    build_for_target(image, segments, fixups, imports, page_size, arm64e, None)
}

/// Encode chains for a deployment target. Older formats hold absolute
/// unauthenticated targets; authenticated arm64e targets remain offsets.
pub fn build_for_target(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &mut [Fixup],
    imports: &[Import],
    page_size: u64,
    arm64e: bool,
    absolute_base: Option<u64>,
) -> DiagnosticResult<Vec<u8>> {
    let Ok(encoded_page_size) = u16::try_from(page_size) else { return Err(page_refused(page_size)) };
    if encoded_page_size == 0 {
        return Err(page_refused(page_size));
    }
    fixups.sort_by_key(|f| f.offset);
    let (absolute, base) = match absolute_base {
        Some(base) => (true, base),
        None => (false, 0),
    };
    match describe(image, segments, fixups, imports, encoded_page_size, arm64e, absolute, base) {
        Ok(table) => match table {
            Some(table) => Ok(table),
            None => Err(too_large()),
        },
        Err(error) => Err(refused(error)),
    }
}

#[cold]
fn page_refused(page_size: u64) -> Diagnostic {
    if page_size == 0 {
        invariant("chained-fixup page size must be nonzero")
    } else {
        unsupported(format!("chained-fixup page size {page_size:#x} exceeds u16"))
    }
}

#[cold]
fn too_large() -> Diagnostic {
    unsupported("chained-fixup table exceeds its 32-bit positions")
}

#[cold]
fn refused(error: PlanError) -> Diagnostic {
    let message = error.to_string();
    if error.unsupported() { unsupported(message) } else { invariant(message) }
}

/// Write the chains of `fixups`, which are in order, and return the table, or
/// `None` if it is too large.
#[expect(clippy::too_many_arguments, reason = "one call, above")]
fn describe(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &[Fixup],
    imports: &[Import],
    page_size: u16,
    arm64e: bool,
    absolute: bool,
    base: u64,
) -> Result<Option<Vec<u8>>, PlanError> {
    let order = plan::segment_order(segments, fixups)?;
    let numbered = plan::number(fixups, imports.len(), arm64e)?;
    let (names, offsets) = plan::names(imports)?;
    let rows = plan::import_rows(imports, &offsets, &numbered.rows)?;
    // The older format for arm64e has 16 bits for a record's number.
    let absolute = absolute && (!arm64e || rows.len() <= 0x10000);
    let encoding = Encoding { absolute, page_size: u64::from(page_size), arm64e, base };
    let pages = plan::chain_segments(image, segments, &order, fixups, &numbered.records, encoding)?;
    Ok(write_table(page_size, encoding.pointer_format(), segments, &pages, &rows, &names))
}
