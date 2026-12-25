use bald_input_types::{InputSectionId, SectionId};
use bald_layout_placement::{Deletions, SectionDels};
use bald_output_rel_metadata::unwind::inputs;
use bald_test_support_eh_frame::{Fixture, Shape};
use std::borrow::Cow;

#[test]
fn equally_sized_inputs_use_their_own_deletions() {
    // Five 24-byte records and a terminator in each input. Only the first
    // has FDEs. Its two FDEs both refer to the last CIE.
    let first = Fixture::new(3, 2, Shape::Last);
    let second = Fixture::new(5, 0, Shape::Grouped);
    bald_test_support_par::par(|par| {
        first.with_inputs(par, |_, a, _, _| {
            second.with_inputs(par, |_, b, _, _| {
                let files = [a[0], b[0]];
                let mut views = inputs(&files);
                let left = views.next().unwrap();
                let right = views.next().unwrap();
                assert!(views.next().is_none());
                let section = SectionId::from_u32(1);
                let old = a[0].section_bytes(1).unwrap();
                let other = b[0].section_bytes(1).unwrap();
                assert_eq!(old.len(), other.len());
                let mut deletions = Deletions::default();
                deletions
                    .insert(InputSectionId::from_u32(0, 1), SectionDels::try_new(vec![(0, 24), (72, 24)]).unwrap());
                deletions.try_insert_unreached(InputSectionId::from_u32(1, 1), vec![(48, 76)]).unwrap();

                // CIE 48 moves to 24 and FDE 96 moves to 48. Its reference
                // lives at 52 and must change from 52 bytes back to 28.
                let mut expected = [&old[24..72], &old[96..]].concat();
                assert_eq!(expected[52..56], 52u32.to_le_bytes());
                expected[52..56].copy_from_slice(&28u32.to_le_bytes());
                assert_eq!(left.bytes(section, &deletions).unwrap().as_ref(), expected);

                // A tail deletion leaves a borrowed prefix. The ordinary
                // string-table section of the same file stays untouched.
                let Cow::Borrowed(prefix) = right.bytes(section, &deletions).unwrap() else {
                    panic!("copied the remaining CIEs");
                };
                assert!(std::ptr::eq(prefix, &other[..48]));
                let Cow::Borrowed(table) = right.bytes(SectionId::from_u32(2), &deletions).unwrap() else {
                    panic!("copied an unchanged section");
                };
                assert!(std::ptr::eq(table, b[0].section_bytes(2).unwrap()));
            });
        });
    });
}
