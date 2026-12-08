//! Check each omitted or selected byte independently of the gap walk.
use super::{Comparison, compare_output};
use bald_input_fingerprint::{FileSpan, SecFp, SectionCheck};
use bald_input_patch_spans::PatchWindow;
use bald_input_patch_spans::union::WindowView;

fn check<const COUNT: usize>() {
    const LEN: usize = 12;
    let raw: [u8; LEN] = kani::any();
    let output: [u8; LEN] = kani::any();
    let windows = if COUNT == 1 {
        [PatchWindow { start: 1, end: 5 }, PatchWindow { start: 0, end: 0 }]
    } else {
        [PatchWindow { start: 0, end: 4 }, PatchWindow { start: 8, end: 12 }]
    };
    let section = SecFp {
        sechash: 0,
        winhash: 0,
        eligible: true,
        pad: false,
        executable: kani::any(),
        body: FileSpan { offset: 0, len: LEN },
        rela: None,
        alloc: true,
        relocated: COUNT != 0,
        check: SectionCheck::Output,
    };
    let decision =
        compare_output(WindowView::Explicit(&windows[..COUNT]), &section, &raw, Some(&(0, LEN as u64)), None, &output);
    let equal = match COUNT {
        0 => raw == output,
        1 => raw[0] == output[0] && raw[5..] == output[5..],
        2 => raw[4..8] == output[4..8],
        _ => unreachable!(),
    };
    assert_eq!(decision.is_unchanged(), equal);
    assert_eq!(matches!(decision, Comparison::Gaps(_)), COUNT == 2 && !section.executable && !equal);
    if let Comparison::Gaps(copies) = decision {
        let [copy] = copies.as_slice() else { panic!("one gap between two relocation fields") };
        assert_eq!((copy.input_start, copy.input_end, copy.output_start), (4, 8, 4));
    }
}

#[kani::proof]
#[kani::unwind(13)]
fn comparison_without_relocations_checks_every_byte() {
    check::<0>();
}

#[kani::proof]
#[kani::unwind(8)]
fn comparison_with_one_relocation_checks_both_gaps() {
    check::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn comparison_with_two_relocations_selects_exactly_the_changed_gap() {
    check::<2>();
}
