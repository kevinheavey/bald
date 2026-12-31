use bald_input_types::{LazyRows, LazySym};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_extract_wrap::{forces_wrapper, real_root};

struct Input<'a>(&'a [LazySym<'a>]);
impl<'a> ExtractionInput<'a> for Input<'a> {
    fn extraction_view(&self) -> ExtractionView<'_, 'a> {
        ExtractionView::Summary { name: "eager.o", data: &[], syms: LazyRows::Ready(self.0), meta: &[], lazy: false }
    }
}
#[test]
fn lazy_wrappers_inherit_weak_binding_but_unused_lazy_originals_are_strong() {
    let weak = [LazySym::WeakUndef(b"foo")];
    let strong = [LazySym::StrongUndef(b"foo")];
    let defined_weak = [LazySym::Def(b"foo")];
    assert!(forces_wrapper::<Input<'_>>(&[], b"foo", true, false));
    assert!(!forces_wrapper::<Input<'_>>(&[], b"foo", false, false));
    assert!(!forces_wrapper(&[Input(&weak)], b"foo", true, false));
    assert!(forces_wrapper(&[Input(&weak), Input(&strong)], b"foo", true, false));
    assert!(!forces_wrapper(&[Input(&strong), Input(&defined_weak)], b"foo", true, false));
    assert!(!forces_wrapper(&[Input(&defined_weak), Input(&strong)], b"foo", false, false));
    assert!(!real_root(&[Input(&weak)], b"foo"));
    assert!(real_root(&[Input(&defined_weak)], b"foo"));
    assert!(forces_wrapper(&[Input(&weak)], b"foo", true, true));
    assert!(!forces_wrapper(&[Input(&defined_weak)], b"foo", true, true));
}

struct LazyInput<'a>(&'a [LazySym<'a>]);
impl<'a> ExtractionInput<'a> for LazyInput<'a> {
    fn extraction_view(&self) -> ExtractionView<'_, 'a> {
        ExtractionView::Summary {
            name: "archive(member.o)",
            data: &[],
            syms: LazyRows::Ready(self.0),
            meta: &[],
            lazy: true,
        }
    }
}
#[test]
fn real_demand_waits_for_original_definitions_and_stops_after_extraction() {
    use bald_resolve_extract_wrap::late_roots;
    let wrap = ["foo".to_owned()];
    let reference = [LazySym::StrongUndef(b"__real_foo")];
    let provider = [LazySym::StrongDef(b"foo")];
    let files = [LazyInput(&reference), LazyInput(&provider)];
    assert!(late_roots(&files, &[true, false], &[]).is_empty());
    let roots = late_roots(&files, &[true, false], &wrap);
    assert_eq!(roots.iter().map(|n| n.as_bytes()).collect::<Vec<_>>(), [b"foo"]);
    assert!(late_roots(&files, &[true, true], &wrap).is_empty());
    let weak = [LazySym::WeakUndef(b"__real_foo")];
    assert_eq!(late_roots(&[Input(&weak)], &[true], &wrap).len(), 1);
}

#[test]
fn batched_roots_match_individual_weak_common_and_forced_bindings() {
    use bald_resolve_extract_wrap::roots;
    let first = [
        LazySym::StrongUndef(b"a"),
        LazySym::WeakUndef(b"b"),
        LazySym::StrongDef(b"c"),
        LazySym::Def(b"d"),
        LazySym::Def(b"g"),
        LazySym::Def(b"h"),
        LazySym::Common(b"common"),
    ];
    let second = [LazySym::StrongUndef(b"g"), LazySym::StrongDef(b"h")];
    let files = [Input(&first), Input(&second)];
    let wrap: Vec<String> =
        ["a", "b", "c", "d", "e", "f", "g", "h", "common", "a"].into_iter().map(str::to_owned).collect();
    let undefined = vec!["b".into(), "plain".into()];
    let lazy = |name: &[u8]| name == b"e" || name == b"g";
    let mut expected = undefined.clone();
    for name in &wrap {
        if forces_wrapper(&files, name.as_bytes(), lazy(name.as_bytes()), name == "b") {
            expected.push(format!("__wrap_{name}").into());
        }
    }
    assert_eq!(roots(&files, &undefined, &wrap, lazy), expected);
}

#[test]
fn batched_roots_differential_binding_matrix() {
    use bald_resolve_extract_wrap::roots;
    let names: [&[u8]; 8] = [b"a", b"b", b"c", b"d", b"e", b"f", b"g", b"h"];
    let wrap: Vec<String> = names.iter().map(|name| std::str::from_utf8(name).unwrap().to_owned()).collect();
    let mut seed = 1796u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..512 {
        let mut rows: [Vec<LazySym<'_>>; 3] = std::array::from_fn(|_| Vec::new());
        for row in &mut rows {
            for &name in &names {
                let symbol = match next() % 6 {
                    0 => None,
                    1 => Some(LazySym::StrongUndef(name)),
                    2 => Some(LazySym::WeakUndef(name)),
                    3 => Some(LazySym::StrongDef(name)),
                    4 => Some(LazySym::Def(name)),
                    _ => Some(LazySym::Common(name)),
                };
                row.extend(symbol);
            }
        }
        let files: Vec<_> = rows.iter().map(|row| Input(row)).collect();
        let forced: Vec<_> = names.iter().map(|_| next() & 1 != 0).collect();
        let lazy: Vec<_> = names.iter().map(|_| next() & 1 != 0).collect();
        let undefined: Vec<_> =
            names.iter().zip(&forced).filter(|(_, forced)| **forced).map(|(name, _)| (*name).into()).collect();
        let mut expected = undefined.clone();
        for (i, name) in wrap.iter().enumerate() {
            if forces_wrapper(&files, name.as_bytes(), lazy[i], forced[i]) {
                expected.push(format!("__wrap_{name}").into());
            }
        }
        let actual = roots(&files, &undefined, &wrap, |name| lazy[names.iter().position(|&n| n == name).unwrap()]);
        assert_eq!(actual, expected);
    }
}

#[test]
fn a_satisfied_version_alias_is_not_demanded_repeatedly() {
    use bald_resolve_extract_wrap::RealRoots;
    let reference = [LazySym::StrongUndef(b"__real_foo")];
    let provider = [LazySym::StrongDef(b"foo@@V")];
    let files = [LazyInput(&reference), LazyInput(&provider)];
    let mut roots = RealRoots::default();
    let wrap = ["foo".to_owned()];
    assert!(bald_test_support_par::par(|par| roots.demand(par, &files, &[true, true], &[])).is_empty());
    assert_eq!(bald_test_support_par::par(|par| roots.demand(par, &files, &[true, true], &wrap)).len(), 1);
    assert!(bald_test_support_par::par(|par| roots.demand(par, &files, &[true, true], &wrap)).is_empty());
}

#[test]
fn late_real_demand_preserves_an_existing_weak_original_reference() {
    use bald_resolve_extract_wrap::late_roots;
    let refs = [LazySym::WeakUndef(b"foo"), LazySym::StrongUndef(b"__real_foo")];
    let provider = [LazySym::StrongDef(b"foo")];
    assert!(late_roots(&[Input(&refs)], &[true], &["foo".into()]).is_empty());
    assert!(late_roots(&[LazyInput(&provider)], &[false], &["foo".into()]).is_empty());
}

#[test]
fn eager_summary_definitions_and_references_keep_their_binding() {
    let symbols = [
        LazySym::WeakUndef(b"weak_ref"),
        LazySym::StrongUndef(b"strong_ref"),
        LazySym::Def(b"weak_def@@VER"),
        LazySym::StrongDef(b"strong_def@@VER"),
        LazySym::Common(b"common"),
    ];
    let files = [Input(&symbols)];
    let wrap = ["weak_ref", "strong_ref", "weak_def", "strong_def", "common"].map(String::from);
    let roots = bald_resolve_extract_wrap::roots(&files, &[], &wrap, |_| false);
    assert_eq!(
        roots.iter().map(|name| name.as_bytes()).collect::<Vec<_>>(),
        [b"__wrap_strong_ref".as_slice(), b"__wrap_strong_def", b"__wrap_common"]
    );
    for (name, expected) in wrap.iter().zip([false, true, false, true, true]) {
        assert_eq!(forces_wrapper(&files, name.as_bytes(), false, false), expected);
    }
}

#[test]
fn a_live_member_keeps_only_its_own_wrapper_bindings() {
    use bald_resolve_extract_wrap::RealRoots;

    let first = [LazySym::Def(b"foo@@V"), LazySym::WeakUndef(b"quiet")];
    let second = [LazySym::StrongUndef(b"foo"), LazySym::WeakUndef(b"bar"), LazySym::StrongUndef(b"bar")];
    let other = [LazySym::StrongDef(b"other")];
    let wrap = ["foo", "bar", "quiet", "foo", "other"].map(String::from);
    let mut files: Vec<_> = (0..256).map(|_| LazyInput(&[])).collect();
    files[0] = LazyInput(&first);
    files[1] = LazyInput(&second);
    files[255] = LazyInput(&other);
    let mut roots = RealRoots::default();
    let mut get = |live: &[bool]| {
        bald_test_support_par::par(|par| roots.wrappers(par, &[], &files, live, &wrap, |_| false))
            .iter()
            .map(|name| name.as_bytes().to_vec())
            .collect::<Vec<_>>()
    };
    let mut live = [true; 256];
    // The weak definition of foo takes precedence over the strong reference.
    assert_eq!(get(&live), [b"__wrap_bar".as_slice(), b"__wrap_other"]);
    // The second member must still have its own record of that reference.
    live[0] = false;
    assert_eq!(get(&live), [b"__wrap_foo"]);
    assert!(get(&live).is_empty());
}

#[test]
fn candidate_lengths_keep_versions_and_complete_spellings() {
    use bald_resolve_extract_wrap::roots;
    let syms = [
        LazySym::StrongDef(b"f@@V"),
        LazySym::StrongDef(b"fg@ver@@V"),
        LazySym::StrongUndef(b"fg@@A"),
        LazySym::Def(b"fg@@B"),
        LazySym::StrongDef(b"further"),
        LazySym::StrongUndef(b"ff"),
        LazySym::StrongUndef(b"longer"),
    ];
    let files = [Input(&syms)];
    // Cross both limits, four names and four different name lengths.
    let wraps =
        ["f", "fg", "ff", "fa", "fb", "further", "fg@ver", "fg@@A", "fgh", "longer", "further", ""].map(String::from);
    for n in 0..=wraps.len() {
        let wrap = &wraps[..n];
        let expected = wrap
            .iter()
            .filter(|s| forces_wrapper(&files, s.as_bytes(), false, false))
            .map(|s| bald_script_name::Name::from(format!("__wrap_{s}")))
            .collect::<Vec<_>>();
        assert_eq!(roots(&files, &[], wrap, |_| false), expected);
    }
}

#[test]
fn option_roots_keep_order_and_duplicates_across_batched_real_names() {
    use bald_resolve_extract_wrap::{option_roots, roots};
    use bald_script_name::Name;
    let refs = [LazySym::WeakUndef(b"weak"), LazySym::WeakUndef(b"later"), LazySym::StrongUndef(b"strong")];
    let defs = [LazySym::StrongDef(b"version@@V1"), LazySym::Def(b"later"), LazySym::Common(b"storage")];
    let files = [Input(&refs), Input(&defs)];
    let mut wrap =
        ["later", "missing", "missing", "weak", "strong", "storage", "version", "weak"].map(String::from).to_vec();
    let mut options = [
        "__real_weak",
        "__real_strong",
        "__real_version",
        "plain",
        "__real_absent",
        "__real_later",
        "__real_missing",
        "__real_storage",
        "weak",
        "__real_strong",
        "__real_weak",
        "__real_",
    ]
    .map(Name::from)
    .to_vec();
    options.push(Name::from(&b"__real_\xff"[..]));
    for empty in [false, true] {
        if empty {
            wrap.push(String::new());
        }
        for n in 0..=options.len() {
            let options = &options[..n];
            let literal = options
                .iter()
                .flat_map(|name| option_roots(&files, std::slice::from_ref(name), &wrap))
                .collect::<Vec<_>>();
            assert_eq!(option_roots(&files, options, &wrap), literal);
            if empty {
                continue;
            }
            let mut expected = literal;
            for name in &wrap {
                let forced = options.iter().any(|root| root.as_bytes() == name.as_bytes());
                if forces_wrapper(&files, name.as_bytes(), false, forced) {
                    expected.push(format!("__wrap_{name}").into());
                }
            }
            assert_eq!(roots(&files, options, &wrap, |_| false), expected);
        }
    }
}
