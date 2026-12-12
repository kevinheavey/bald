#![cfg(kani)]

use bald_args_state::ElfLayoutState;
use bald_layout_control::{InvalidSectionAddress, ShortSection};

fn target(index: usize) -> (ShortSection, &'static str) {
    match index {
        0 => (ShortSection::Text, ".text"),
        1 => (ShortSection::Data, ".data"),
        2 => (ShortSection::Bss, ".bss"),
        _ => unreachable!(),
    }
}

fn check_precedence(i: usize) {
    let mut layout = std::mem::ManuallyDrop::new(ElfLayoutState::default());
    let lld: bool = kani::any();
    let (first_short, second_short): (bool, bool) = kani::any();
    let (section, name) = target(i);
    layout.args.section_start.reserve_exact(2);
    let (first, second, other): (u64, u64, u64) = kani::any();
    let apply = |layout: &mut ElfLayoutState, short, addr| {
        if short {
            assert!(layout.set_short_section_start(section, Ok(addr), lld).is_ok());
        } else {
            layout.set_section_start((name.into(), addr), lld);
        }
    };
    apply(&mut layout, first_short, first);
    layout.set_section_start((".extra".into(), other), lld);
    apply(&mut layout, second_short, second);

    let short = if second_short { Some(second) } else { first_short.then_some(first) };
    assert!(layout.check_short_section_starts().is_ok());
    assert_eq!(layout.args.section_start.len(), 2);
    assert_eq!(layout.args.section_start[0].0, name);
    assert_eq!(layout.args.section_start[0].1, if lld { short.unwrap_or(second) } else { second });
    assert_eq!(layout.args.section_start[1].0, ".extra");
    assert_eq!(layout.args.section_start[1].1, other);
    for j in 0..3 {
        assert_eq!(layout.args.control.short_segment_starts[j], if i == j { short } else { None });
    }
    kani::cover!(lld && first_short && !second_short && first != second, "LLD short overrides a later named address");
}

#[kani::proof]
#[kani::unwind(10)]
fn section_start_text_precedence() {
    check_precedence(0);
}

#[kani::proof]
#[kani::unwind(10)]
fn section_start_data_precedence() {
    check_precedence(1);
}

#[kani::proof]
#[kani::unwind(10)]
fn section_start_bss_precedence() {
    check_precedence(2);
}

#[kani::proof]
#[kani::unwind(10)]
fn section_start_error_replacement() {
    let mut layout = std::mem::ManuallyDrop::new(ElfLayoutState::default());
    let lld: bool = kani::any();
    let i = kani::any_where(|i: &usize| *i < 3);
    let j = kani::any_where(|j: &usize| *j < 3);
    let (first, name) = target(i);
    let (second, _) = target(j);
    let result = layout.set_short_section_start(first, Err(InvalidSectionAddress("a".into())), lld);
    assert_eq!(result.is_ok(), lld);
    if lld {
        assert!(layout.set_short_section_start(second, Err(InvalidSectionAddress("b".into())), true).is_ok());
        layout.set_section_start((name.into(), 0), true);
        let repair: bool = kani::any();
        if repair {
            assert!(layout.set_short_section_start(first, Ok(0), true).is_ok());
        }
        let error = layout.check_short_section_starts().err();
        let accepted = error.is_none();
        let expected = if repair && i == j {
            None
        } else if repair || j <= i {
            Some("b")
        } else {
            Some("a")
        };
        assert_eq!(error.as_ref().map(|e| e.0.as_ref()), expected);
        kani::cover!(accepted, "a later short repairs its own invalid address");
        kani::cover!(repair && i != j && !accepted, "a different section still has an invalid address");
    }
}
