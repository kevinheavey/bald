use bald_gc_unwind::{ArmedFdeGroup, Fde, Marks, expand_live_dependents};
use bald_input_types::InputSectionId;

/// The live sections of one file, which refer to nothing.
struct Bits(u8);

impl Marks for Bits {
    fn live(&self, section: InputSectionId) -> bool {
        self.0 & (1 << section.section().index()) != 0
    }
    fn mark(&mut self, _: InputSectionId, target: InputSectionId) -> bool {
        let new = !self.live(target);
        self.0 |= 1 << target.section().index();
        new
    }
    fn expand(&mut self, _: InputSectionId, _: &mut Vec<InputSectionId>) {}
}

#[test]
fn empty_edges_still_advance_a_reversed_conditional_chain() {
    let section = |index| InputSectionId::from_usize_unchecked(0, index);
    let group = ArmedFdeGroup {
        fdes: vec![
            Fde { func: section(1), lsda_start: 0, lsda_len: 1 },
            Fde { func: section(0), lsda_start: 1, lsda_len: 1 },
        ],
        lsdas: vec![section(2), section(1)],
    };
    let mut bits = Bits(1);
    for expected_change in [true, true, false] {
        let (ordinary, changed) = expand_live_dependents(&group, &mut bits);
        assert!(ordinary.is_empty());
        assert_eq!(changed, expected_change);
    }
    assert_eq!(bits.0, 0b111);
}
