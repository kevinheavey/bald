use bald_pe_incr_model::{OutputState, output_for, permission_routing_changed};

#[test]
fn permission_edits_cannot_hide_behind_another_owners_flags() {
    let outputs = [output(b".custom", 0xc0000040, 0x1000)];
    assert!(permission_routing_changed(&outputs, &[0x40000040], &[0xc0000040]));
    assert!(permission_routing_changed(&outputs, &[0xc0000040], &[0x40000040]));
    assert!(!permission_routing_changed(&outputs, &[0xc0000040], &[0xc0000040]));
}

#[test]
fn retiring_a_permission_variant_changes_same_named_output_routing() {
    let outputs = [output(b".custom", 0x40000040, 0x1000), output(b".custom", 0xc0000040, 0x2000)];
    let both = [0x40000040, (1u64 << 32) | 0xc0000040];
    assert!(permission_routing_changed(&outputs, &both, &both[..1]));
    assert!(!permission_routing_changed(&outputs, &both, &both));
    assert!(!permission_routing_changed(&outputs, &both, &[]));
}

fn output(name: &[u8], chars: u32, rva: u64) -> OutputState {
    OutputState { name: name.to_vec(), chars, rva, file_off: 0, size: 4, raw: 4, reserve: (4, 64), cursor: 4 }
}

#[test]
fn same_name_variants_retain_their_permissions_after_an_explicit_merge() {
    let mut outputs = vec![
        output(b".data", 0xc0000040, 0x1000),
        output(b".data", 0xd0000040, 0x2000),
        output(b"target", 0x40000040, 0x3000),
    ];
    assert_eq!(output_for(&outputs, &[], b".data$a", 0xc0300040), Some(0));
    assert_eq!(output_for(&outputs, &[], b".data$b", 0xd0300040), Some(1));
    assert_eq!(output_for(&outputs, &[], b".data$x", 0x60000020), None);
    outputs[0].rva = 0;
    let merges = [(b".data".to_vec(), 2)];
    assert_eq!(output_for(&outputs, &merges, b".data$a", 0xc0300040), Some(2));
    assert_eq!(output_for(&outputs, &merges, b".data$b", 0xd0300040), Some(1));
}

#[test]
fn a_unique_gnu_output_keeps_its_combined_characteristics() {
    let outputs = [output(b".data", 0xd0000040, 0x1000)];
    assert_eq!(output_for(&outputs, &[], b".data$a", 0xc0300040), Some(0));
}

#[test]
fn only_same_named_outputs_with_other_permissions_change_routing() {
    const FLAGS: [u32; 4] = [0x4000_0040, 0xC000_0040, 0x6000_0020, 0x4200_0040];
    let outputs: Vec<_> = (0..6).map(|at| output([b".a".as_slice(), b".b"][at % 2], 0, 0x1000)).collect();
    let summary = |mut seed: usize| {
        let mut words = Vec::new();
        for out in 0..7_u64 {
            if seed % 5 < 4 {
                words.push((out << 32) | u64::from(FLAGS[seed % 5]));
            }
            seed /= 5;
        }
        words
    };
    for seed in 0..4_000 {
        let (before, after) = (summary(seed * 7_919 % 78_125), summary(seed * 104_729 % 78_125));
        let differs = |old: &u64, new: &u64| {
            let (Some(a), Some(b)) = (outputs.get((old >> 32) as usize), outputs.get((new >> 32) as usize)) else {
                return false;
            };
            a.name == b.name && (old ^ new) & 0xE000_0000 != 0
        };
        let gone = before.iter().filter(|old| !after.contains(old));
        let expected = gone.clone().any(|old| old >> 32 == 6 || after.iter().any(|new| differs(old, new)));
        assert_eq!(permission_routing_changed(&outputs, &before, &after), expected, "{before:x?} {after:x?}");
    }
}
