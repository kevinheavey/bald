use bald_pe_export_request::ExportRequest;
use bald_pe_write_exports::{ExportOptions, plan};
use bald_pe_write_types::StdcallExports;
use rustc_hash::FxHashMap;

fn options(requests: &[ExportRequest], stdcall: StdcallExports) -> ExportOptions<'_> {
    ExportOptions {
        requests,
        all_symbols: false,
        filter: Default::default(),
        dll_name: b"audit.dll",
        image_base: 0,
        stdcall,
    }
}

fn request(name: String) -> ExportRequest {
    ExportRequest::new(
        name.clone().into(),
        bald_pe_write_types::ExportTarget::Local(name.into()),
        bald_pe_export_request::ExportNumbering::Auto,
    )
}

#[test]
fn identical_keys_keep_the_first_request_from_the_preferred_source() {
    let first = request("same".into());
    let mut second = first.clone();
    second.data = true;
    second.private = true;
    for prefix in 0..=2 {
        let command_line = vec![request("unused".into()); 2 - prefix];
        let result = bald_test_support_par::par(|par| {
            plan(
                par,
                (&[], &[]),
                &FxHashMap::default(),
                options(&command_line, StdcallExports::default()),
                false,
                vec![first.clone(), second.clone()],
                false,
            )
        })
        .unwrap();
        assert_eq!(result.requests[0].data, prefix == 1);
        assert_eq!(result.requests[0].private, prefix == 1);
        assert!(result.warnings.is_empty());
    }
}

#[test]
fn reverse_sorted_duplicates_are_numbered_by_name_with_stdcall_renames() {
    let mut input: Vec<_> = (0..3).rev().map(|i| request(format!("f{i}@8"))).collect();
    input.extend(input.clone());
    let entries = |kill_at, add_alias| {
        let stdcall = StdcallExports { kill_at, add_alias, ..Default::default() };
        let result = bald_test_support_par::par(|par| {
            plan(par, (&[], &[]), &FxHashMap::default(), options(&[], stdcall), true, input.clone(), false)
        })
        .unwrap();
        assert!(result.warnings.is_empty());
        assert!(result.edata.is_some());
        result
            .requests
            .into_iter()
            .map(|r| (r.name.to_string(), r.target_name().to_string(), r.ordinal))
            .collect::<Vec<_>>()
    };
    let entry = |name: &str, target: &str, ordinal: u16| (name.to_owned(), target.to_owned(), ordinal);
    assert_eq!(entries(false, false), [entry("f0@8", "f0@8", 1), entry("f1@8", "f1@8", 2), entry("f2@8", "f2@8", 3)]);
    assert_eq!(entries(true, false), [entry("f0", "f0@8", 1), entry("f1", "f1@8", 2), entry("f2", "f2@8", 3)]);
    assert_eq!(
        entries(false, true),
        [
            entry("f0", "f0@8", 1),
            entry("f0@8", "f0@8", 2),
            entry("f1", "f1@8", 3),
            entry("f1@8", "f1@8", 4),
            entry("f2", "f2@8", 5),
            entry("f2@8", "f2@8", 6),
        ]
    );
}

/// GNU ld goes by the order of the names before, and lld-link by that of the requests.
#[test]
fn functions_that_kill_at_gives_one_name_leave_the_first() {
    let names = ["z@8", "x@4", "z@4", "x", "@z@8", "w@@4"];
    for msvc in [false, true] {
        for reversed in [false, true] {
            let mut input = names.map(|name| request(name.into())).to_vec();
            if reversed {
                input.reverse();
            }
            let stdcall = StdcallExports { kill_at: true, msvc, mingw: msvc, ..Default::default() };
            let result = bald_test_support_par::par(|par| {
                plan(par, (&[], &[]), &FxHashMap::default(), options(&input, stdcall), true, input.clone(), false)
            })
            .unwrap();
            let left: Vec<_> =
                result.requests.iter().map(|r| (r.name.to_string(), r.target_name().to_string())).collect();
            let expected = match (msvc, reversed) {
                (false, _) => [("w@", "w@@4"), ("x", "x"), ("z", "@z@8")],
                (true, false) => [("w", "w@@4"), ("x", "x@4"), ("z", "z@8")],
                (true, true) => [("w", "w@@4"), ("x", "x"), ("z", "@z@8")],
            };
            assert_eq!(left, expected.map(|(name, target)| (name.to_owned(), target.to_owned())), "{msvc} {reversed}");
        }
    }
}
