use bald_input_types::InputSectionId;
use bald_layout_bin_ordering::{reorder_inputs, reorder_matching};
use bald_layout_script_types::ScriptItem;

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
