use bald_macho_core::OutSec;
use bald_macho_section_renames::by_name::{ByName, own_names};

#[test]
fn many_sections_are_found_as_a_few_are() {
    let mut by_name = ByName::default();
    let mut out_secs = Vec::new();
    for step in 0..4 * ByName::MIN {
        // Sections of the same name in one segment and in others.
        let name = |at: usize| (format!("__S{}", at % 3), format!("__s{}", at % 150));
        for at in [step, step * 7, 1000] {
            let (segment, sect) = name(at);
            assert_eq!(
                by_name.find(&out_secs, own_names, (&segment, &sect)),
                out_secs.iter().position(|out| own_names(out) == (&segment, &sect)),
            );
        }
        let (segment, sect) = name(step);
        out_secs.push(OutSec {
            segname: segment,
            sectname: sect,
            flags: 0,
            align_pow2: 0,
            extent: u64::into(0),
            addr: 0,
            offset: 0,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: Vec::new(),
        });
    }
}
