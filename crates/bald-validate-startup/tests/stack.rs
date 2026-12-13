#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, Section, Segment};
use bald_validate_invocation::Driver;
use bald_validate_startup::check_stack;
use object::elf;

fn object(marker: Option<bool>) -> Elf<'static> {
    let sections = marker
        .into_iter()
        .map(|executable| Section {
            name: b".note.GNU-stack",
            kind: elf::SHT_PROGBITS,
            flags: if executable { 4 } else { 0 },
            addr: 0,
            offset: 0,
            size: 0,
            align: 1,
            entsize: 0,
            link: 0,
            info: 0,
            data: &[],
        })
        .collect();
    Elf { kind: 1, sections, entry: 0, phoff: 0, segments: vec![], symbols: vec![], relas: vec![] }
}

fn output(stack: Option<(u32, u64)>) -> Elf<'static> {
    let mut image = object(None);
    image.kind = 2;
    if let Some((flags, align)) = stack {
        image.segments.push(Segment {
            kind: elf::PT_GNU_STACK,
            flags,
            offset: 0,
            vaddr: 0,
            filesz: 0,
            memsz: 0,
            align,
        });
    }
    image
}

#[test]
fn explicit_stack_policy_and_driver_defaults() {
    let ro = Some(false);
    let x = Some(true);
    for (a, b, gnu, lld) in [
        (None, None, None, true),
        (None, ro, Some(7), true),
        (ro, ro, Some(6), true),
        (ro, x, Some(7), false),
        (None, x, Some(7), false),
        (x, x, Some(7), false),
    ] {
        for objects in [[object(a), object(b)], [object(b), object(a)]] {
            for stack in [None, Some((6, 16)), Some((7, 16)), Some((6, 0)), Some((7, 0))] {
                let image = output(stack);
                let check = |driver, policy| check_stack(&objects, &image, Some(driver), policy).is_ok();
                assert_eq!(check(Driver::Gnu, None), stack == gnu.map(|f| (f, 16)));
                assert_eq!(check(Driver::Lld, None), lld && stack == Some((6, 0)));
                assert_eq!(check(Driver::Gnu, ro), stack == Some((6, 16)));
                assert_eq!(check(Driver::Gnu, x), stack == Some((7, 16)));
                assert_eq!(check(Driver::Lld, ro), lld && stack == Some((6, 0)));
                assert_eq!(check(Driver::Lld, x), stack == Some((7, 0)));
            }
        }
    }
}

#[test]
fn reject_duplicate_or_malformed_stack_declarations() {
    let mut image = output(Some((6, 16)));
    let mut input = [object(Some(false))];
    for driver in [None, Some(Driver::Gnu)] {
        check_stack(&input, &image, driver, None).unwrap();
    }
    let valid = image.segments[0];
    for invalid in [
        Segment { flags: 7, ..valid },
        Segment { flags: 4, ..valid },
        Segment { align: 8, ..valid },
        Segment { offset: 1, ..valid },
        Segment { vaddr: 1, ..valid },
        Segment { memsz: 1, ..valid },
        Segment { filesz: 1, ..valid },
    ] {
        image.segments[0] = invalid;
        assert!(check_stack(&input, &image, None, None).is_err());
    }
    image.segments[0] = valid;
    image.segments.push(valid);
    assert!(check_stack(&input, &image, None, None).is_err());
    image.segments.pop();
    let note = input[0].sections[0];
    input[0].sections.push(note);
    assert!(check_stack(&input, &image, None, None).is_err());
    input[0].sections.pop();
    input[0].sections[0].flags = 2;
    assert!(check_stack(&input, &image, None, None).is_err());
}
