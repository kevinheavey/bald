//! How large the output file will be, before the image is laid out.
use bald_macho_core::OutSec;
use bald_macho_input::MachoObject;
use bald_macho_output_early::EarlyOutput;

/// What the objects hold: the bytes of sections that an image has in its
/// file, and symbols.
#[derive(Clone, Copy, Default)]
pub struct Inputs {
    sections: u64,
    symbols: u64,
}

pub fn expect_inputs(early: Option<&EarlyOutput<'_>>, objects: &[MachoObject<'_>]) -> Inputs {
    let Some(early) = early else { return Inputs::default() };
    let kept = objects.iter().flat_map(|object| &object.sections).filter(|section| {
        !section.in_segment(bald_macho_types::Segment::Dwarf) && !bald_macho_types::is_zerofill_type(section.flags)
    });
    let sections = kept.map(|section| section.size).sum();
    // Dead code, folded code and shared strings leave out half at most, in
    // the captured links of 16 MB and more.
    early.expect(sections / 2);
    Inputs { sections, symbols: objects.iter().map(|object| object.symbols.len() as u64).sum() }
}

/// The image but for its synthetic sections, then a symbol table that holds
/// as much of the objects' symbols and `names` bytes as it does of their
/// sections: within a quarter of its size in the captured links.
pub fn expect_merged(early: Option<&EarlyOutput<'_>>, out_secs: &[OutSec], inputs: Inputs, names: Option<usize>) {
    let Some(early) = early else { return };
    let file_backed = out_secs.iter().filter(|section| !section.zerofill);
    let image: u64 = file_backed.map(|section| section.extent.allocated()).sum();
    let kept = image as f64 / inputs.sections.max(1) as f64;
    let symbols = names.map_or(0, |names| inputs.symbols * 16 + names as u64);
    early.expect(image + (symbols as f64 * kept.min(1.0)) as u64);
}
