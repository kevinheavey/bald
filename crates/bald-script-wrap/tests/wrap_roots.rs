use bald_script_name::Name;
use bald_script_wrap::roots::wrap_roots;

#[test]
fn gc_roots_apply_lld_wrapping_without_changing_gnu_names() {
    let roots: Vec<Name> = ["foo", "__real_foo", "__wrap_foo", "__real_other"].into_iter().map(Name::from).collect();
    let wrap = ["foo".to_owned()];
    let bytes = |names: Vec<Name>| names.into_iter().map(|name| name.as_bytes().to_vec()).collect::<Vec<_>>();
    assert_eq!(
        bytes(wrap_roots(roots.clone(), &wrap, true)),
        [b"__wrap_foo".to_vec(), b"foo".to_vec(), b"__wrap_foo".to_vec(), b"__real_other".to_vec()]
    );
    assert_eq!(bytes(wrap_roots(roots.clone(), &wrap, false)), bytes(roots));
}

#[test]
fn original_script_reads_are_preserved_before_lld_wrap_redirection() {
    let script = bald_script::parse("a = foo; b = __real_foo; c = DEFINED(foo); PROVIDE(unused = foo);").unwrap();
    let mut roots = Vec::new();
    bald_script_wrap::roots::original_reads(
        script.sections.as_ref(),
        &[("alias".into(), "foo".into())],
        &["foo".into()],
        &mut roots,
    );
    assert_eq!(
        roots.iter().filter(|(_, condition)| condition.is_none()).map(|(n, _)| n.as_bytes()).collect::<Vec<_>>(),
        [b"foo", b"foo"]
    );
    assert!(roots.iter().any(|(name, condition)| {
        name.as_bytes() == b"foo" && condition.as_ref().is_some_and(|name| name.as_bytes() == b"unused")
    }));
}

#[test]
fn data_and_aliases_precede_conditional_assignment_reads() {
    let script = bald_script::parse(
        "SECTIONS { PROVIDE(top = foo + other); ASSERT(bar, \"missing\") .out : { LONG(baz) PROVIDE(inner = foo + foo); z = bar; } }",
    ).unwrap();
    let wrap = ["foo".into(), "bar".into(), "baz".into()];
    let mut roots = vec![("existing".into(), None)];
    bald_script_wrap::roots::original_reads(
        script.sections.as_ref(),
        &[("alias".into(), "foo".into())],
        &wrap,
        &mut roots,
    );
    assert_eq!(
        roots,
        [
            ("existing".into(), None),
            ("bar".into(), None),
            ("baz".into(), None),
            ("foo".into(), None),
            ("foo".into(), Some("top".into())),
            ("foo".into(), Some("inner".into())),
            ("foo".into(), Some("inner".into())),
            ("bar".into(), None),
        ]
    );
    let implicit = bald_input_script::ImplicitScript {
        assignments: script.sections.as_ref().unwrap().symbol_assignments().cloned().collect(),
        sections: script.sections,
        ..Default::default()
    };
    let mut from_implicit = Vec::new();
    bald_script_wrap::roots::original_implicit(&implicit, &wrap, &mut from_implicit);
    assert_eq!(from_implicit, [&roots[1..3], &roots[4..], &roots[4..]].concat());
}
