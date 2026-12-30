use bald_pe_export_request::ExportRequest;
use rustc_hash::FxHashMap;

fn request(name: String, ordinal: Option<u16>) -> ExportRequest {
    ExportRequest::new(
        name.clone().into(),
        bald_pe_write_types::ExportTarget::Local(name.into()),
        bald_pe_export_request::ExportNumbering::gnu(ordinal.and_then(std::num::NonZeroU16::new), false),
    )
}

/// GNU ld's names after `--kill-at` and `--add-stdcall-alias`.
fn stdcall_names(requests: &mut FxHashMap<bstr::BString, ExportRequest>, stdcall: bald_pe_write_types::StdcallExports) {
    if stdcall.add_alias {
        super::add_stdcall_aliases(requests, stdcall.kill_at);
    }
    if stdcall.kill_at {
        *requests = super::cut_merged(std::mem::take(requests), true);
    }
}

#[test]
fn vectorcall_stdcall_alias_keeps_the_original_target() {
    let original = request("vfa@@4".into(), None);
    let mut requests: FxHashMap<_, _> = [(original.name.clone(), original)].into_iter().collect();
    stdcall_names(&mut requests, bald_pe_write_types::StdcallExports { add_alias: true, ..Default::default() });
    assert!(requests.contains_key(b"vfa".as_slice()));
    assert!(!requests.contains_key(b"vfa@".as_slice()));
    assert_eq!(requests[b"vfa".as_slice()].target_name(), "vfa@@4");
}

#[test]
fn gnu_export_renaming_uses_last_at_for_kill_and_first_for_alias() {
    for (name, killed, alias) in
        [("sf@8", "sf", "sf"), ("vf@@16", "vf@", "vf"), ("@fast@8", "fast", "fast"), ("cpp@x", "cpp", "cpp")]
    {
        for kill in [false, true] {
            let original = request(name.into(), None);
            let mut requests: FxHashMap<_, _> = [(original.name.clone(), original)].into_iter().collect();
            stdcall_names(
                &mut requests,
                bald_pe_write_types::StdcallExports { kill_at: kill, add_alias: !kill, ..Default::default() },
            );
            assert!(requests.contains_key(if kill { killed } else { alias }.as_bytes()));
            assert_eq!(requests.len(), if kill { 1 } else { 2 });
        }
    }
}

#[test]
fn gnu_kill_at_and_alias_leave_cxx_names_alone() {
    for (kill_at, add_alias) in [(true, false), (false, true), (true, true)] {
        let original = request("?foo@@YAXXZ".into(), None);
        let mut requests: FxHashMap<_, _> = [(original.name.clone(), original)].into_iter().collect();
        stdcall_names(&mut requests, bald_pe_write_types::StdcallExports { kill_at, add_alias, ..Default::default() });
        assert_eq!(requests.keys().map(|k| k.to_string()).collect::<Vec<_>>(), ["?foo@@YAXXZ"]);
        assert!(requests[b"?foo@@YAXXZ".as_slice()].renames.as_ref().is_none_or(|r| !r.killed));
    }
}

#[test]
fn gnu_aliases_are_plain_and_precede_kill_at() {
    for kill_at in [false, true] {
        let mut original = request("vf@@16".into(), Some(3));
        original.numbering =
            bald_pe_export_request::ExportNumbering::strict(original.numbering.number(), true).unwrap();
        original.private = true;
        original.data = true;
        original.constant = true;
        let mut requests: FxHashMap<_, _> = [(original.name.clone(), original)].into_iter().collect();
        stdcall_names(
            &mut requests,
            bald_pe_write_types::StdcallExports { kill_at, add_alias: true, ..Default::default() },
        );
        let alias = &requests[b"vf".as_slice()];
        assert_eq!(alias.target_name(), "vf@@16");
        assert_eq!(alias.ordinal(), None);
        assert!(!alias.noname() && !alias.private && !alias.data && !alias.constant);
        assert!(requests.contains_key(if kill_at { b"vf@".as_slice() } else { b"vf@@16".as_slice() }));
    }
}

#[test]
fn killed_alias_preserves_explicit_export_metadata() {
    for name in ["sf@8", "@ff@8"] {
        let mut original = request(name.into(), Some(7));
        original.numbering =
            bald_pe_export_request::ExportNumbering::strict(original.numbering.number(), true).unwrap();
        original.private = true;
        original.data = true;
        original.constant = true;
        let mut requests: FxHashMap<_, _> = [(original.name.clone(), original)].into_iter().collect();
        stdcall_names(
            &mut requests,
            bald_pe_write_types::StdcallExports { kill_at: true, add_alias: true, ..Default::default() },
        );
        let export = requests.values().next().unwrap();
        assert_eq!(requests.len(), 1);
        assert_eq!(export.ordinal(), Some(7));
        assert!(export.noname() && export.private && export.data && export.constant);
        assert_eq!(*export.target_name(), name);
    }
}
