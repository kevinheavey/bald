use bald_args_elf::SectionOrder;
use bald_input_types::InputSectionId;
use bald_layout_bin_ordering::{reorder_inputs, reorder_matching, shuffle_before_ordering};
use bald_layout_script_types::{OutSecs, ScriptItem, ScriptOrderGroup, ScriptSecPlan};

#[test]
fn ordering_changes_only_selected_inputs_in_a_script_group() {
    for mask in 0u32..256 {
        let mut items: Vec<_> = (0..8)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    ScriptItem::Align(1 << i)
                } else {
                    ScriptItem::Input {
                        section: InputSectionId::from_u32(0, i),
                        align: 1,
                        advance: u64::from(i),
                        sh_type: 1,
                        merge: false,
                        scripted: true,
                    }
                }
            })
            .collect();
        let mut ids: Vec<_> = (0..8).filter(|i| mask & (1 << i) != 0).rev().collect();
        reorder_inputs(&mut items, <[_]>::reverse);
        let mut even = ids.iter().rev().copied().filter(|id| id % 2 == 0).collect::<Vec<_>>().into_iter();
        for id in &mut ids {
            if *id % 2 == 0 {
                *id = even.next().unwrap();
            }
        }
        reorder_matching(&mut items, |id| id.section().index().is_multiple_of(2), <[_]>::reverse);
        let mut ids = ids.into_iter();
        for (at, item) in items.iter().enumerate() {
            if mask & (1 << at) == 0 {
                assert!(matches!(item, ScriptItem::Align(align) if *align == 1 << at));
            } else {
                let Some(index) = ids.next() else { panic!("missing input") };
                assert!(matches!(item, ScriptItem::Input { section, advance, .. }
                    if section.section().index() == index && *advance == index as u64));
            }
        }
    }
}

/// Each rule was read again for each output section, though one input cannot move.
#[test]
fn lone_inputs_meet_no_shuffle_rule() {
    const COUNT: u32 = 50_000;
    let mut outputs = OutSecs::default();
    let mut plans: Vec<_> = (0..COUNT)
        .map(|index| ScriptSecPlan {
            input_policy: 0,
            memory_eligible: false,
            zero_contents: false,
            address_sensitive: false,
            out_sec: outputs.get_sec(format!("s{index}").as_bytes(), 2, 1),
            subalign: None,
            items: vec![
                ScriptItem::Align(4),
                ScriptItem::Input {
                    section: InputSectionId::from_u32(0, index),
                    align: 1,
                    advance: 1,
                    sh_type: 1,
                    merge: false,
                    scripted: true,
                },
            ],
            order_groups: vec![ScriptOrderGroup::Unsorted(0..2)],
        })
        .collect();
    let rules = (0..COUNT).map(|index| (format!("s{index}").into(), u64::from(index))).collect::<Vec<_>>();
    let order = SectionOrder::ShuffleMatching(rules.into());
    // Without files a look at any name would panic.
    let modes = (true, false, true, false);
    let reordered = bald_test_support_par::par(|par| {
        shuffle_before_ordering(
            par,
            &Default::default(),
            &[],
            modes,
            &order,
            &Default::default(),
            (&mut outputs, &mut [], &mut plans),
        )
    });
    assert!(reordered.unwrap());
    assert!(plans.iter().all(|plan| matches!(plan.items[..], [ScriptItem::Align(4), ScriptItem::Input { .. }])));
}
