//! How large the output file will be, before the image is laid out.
use bald_macho_core::OutSec;
use bald_macho_input::MachoObject;
use bald_macho_output_early::EarlyOutput;

/// Dead code, folded code and shared strings leave out half of what the
/// objects hold at most, in the captured links of 16 MB and more.
pub fn expect_inputs(early: Option<&EarlyOutput<'_>>, objects: &[MachoObject<'_>]) {
    let Some(early) = early else { return };
    let sections = objects.iter().flat_map(|object| &object.sections);
    let kept = sections.filter(|section| {
        !section.in_segment(bald_macho_types::Segment::Dwarf) && !bald_macho_types::is_zerofill_type(section.flags)
    });
    early.expect(kept.map(|section| section.size).sum::<u64>() / 2);
}

/// The image but for its synthetic sections, and at least half of the bytes
/// of its symbols' names, in the string table.
pub fn expect_merged(early: Option<&EarlyOutput<'_>>, out_secs: &[OutSec], names: usize) {
    let Some(early) = early else { return };
    let sections = out_secs.iter().filter(|section| !section.zerofill);
    early.expect(sections.map(|section| section.extent.allocated()).sum::<u64>() + names as u64 / 2);
}
