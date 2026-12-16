use bald_layout_bin_classify::uses_default_init_priority;
use bald_script_sections::{InputSpecId, Place, Sections};

#[test]
fn overwrite_retains_builtin_priority_only_for_unclaimed_inputs() {
    let mut script = Sections::from_parsed(vec![], vec![], vec![], vec![], vec![], vec![]);
    let claimed =
        Place::Into { name: b".init_array", rank: InputSpecId::from_u32(0), sort: Default::default(), keep: false };
    assert!(uses_default_init_priority(None, None));
    script.lld = true;
    assert!(!uses_default_init_priority(Some(&script), None));
    script.default_precedes = true;
    assert!(uses_default_init_priority(Some(&script), None));
    assert!(!uses_default_init_priority(Some(&script), Some(claimed)));
}
