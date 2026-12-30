//! The alignment of thread-local data, which the thread-local directory has
//! in its characteristics. Full links and relinks share it. The proof that it
//! is enough for each section is in `verification/aeneas/TlsAlignment.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]

use bald_coff_types::section_family::is_tls;
use bald_coff_types::{IMAGE_SCN_ALIGN_MASK, SectionHeader, align_of_characteristics};
use bald_pe_write_plan::Placement;

/// `IMAGE_SCN_ALIGN_8192BYTES` is the largest there is.
const LARGEST: u64 = 8192;

/// The largest alignment of the sections of an object that `section` gives
/// characteristics for, or zero if there is none.
#[inline]
pub fn largest(count: usize, section: impl Fn(usize) -> Option<u32>) -> u64 {
    let mut largest = 0;
    for index in 0..count {
        if let Some(characteristics) = section(index) {
            let align = align_of_characteristics(characteristics);
            if align > largest {
                largest = align;
            }
        }
    }
    if largest > LARGEST { LARGEST } else { largest }
}

/// The largest alignment of the thread-local sections of an object that are
/// in the image, or zero if there is none. `placement` and `name` have those
/// of the sections by index, as far as `count`.
pub fn placed<'a, 'b>(
    sections: &[SectionHeader],
    count: usize,
    placement: impl Fn(usize) -> &'b Placement,
    name: impl Fn(usize) -> &'a [u8],
) -> u64 {
    let count = if count < sections.len() { count } else { sections.len() };
    largest(count, |index| {
        let placement = placement(index);
        if placement.dropped() || placement.folded || !is_tls(name(index)) {
            None
        } else {
            Some(sections[index].characteristics)
        }
    })
}

/// The characteristics of a directory for data with these alignments, each
/// from `largest`. The bits for anything else stay.
pub fn characteristics(old: u32, alignments: &[u64]) -> u32 {
    let mut align = 0;
    for index in 0..alignments.len() {
        if alignments[index] > align {
            align = alignments[index];
        }
    }
    let bits = if align == 0 { 0 } else { (align.trailing_zeros() + 1) << 20 };
    (old & !IMAGE_SCN_ALIGN_MASK) | bits
}
