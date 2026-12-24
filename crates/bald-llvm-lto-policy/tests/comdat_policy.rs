use bald_llvm_lto_policy::{comdat::Policy, native};

#[test]
fn rejected_groups_persist_across_metadata_refreshes() {
    let mut policy = Policy::default();
    policy.add(&[(1, b"g".to_vec())]);
    policy.add(&[(1, b"g".to_vec()), (0, b"h".to_vec())]);
    assert_eq!(policy.modules().into_iter().collect::<Vec<_>>(), vec![0, 1]);
    let mut files = (0..2)
        .map(|_| native::File {
            groups: vec![native::Group { name: b"g".as_slice().into(), flags: 1 }],
            symbols: vec![],
        })
        .collect::<Vec<_>>();
    policy.annotate(&mut files);
    assert_eq!(files[0].groups[0].flags, 1);
    assert_eq!(files[1].groups[0].flags, 3);
}

#[test]
fn positive_choices_preserve_only_the_selected_module_group() {
    let mut policy = Policy::default();
    policy.preserve(&[(1, b"chosen".to_vec())]);
    assert!(policy.modules().is_empty(), "positive choices need no LLVM body rewriting");
    let mut files = (0..2)
        .map(|_| native::File {
            groups: vec![
                native::Group { name: b"chosen".as_slice().into(), flags: 1 },
                native::Group { name: b"ordinary".as_slice().into(), flags: 0 },
            ],
            symbols: vec![],
        })
        .collect::<Vec<_>>();
    policy.annotate(&mut files);
    assert_eq!(files[0].groups[0].flags, 1);
    assert_eq!(files[1].groups[0].flags, 5);
    assert_eq!(files[1].groups[1].flags, 0);
    policy.add(&[(1, b"chosen".to_vec())]);
    policy.annotate(&mut files);
    assert_eq!(files[1].groups[0].flags, 3, "a later rejection takes precedence");
}
