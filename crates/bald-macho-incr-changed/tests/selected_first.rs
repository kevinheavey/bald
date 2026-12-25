use bald_macho_incr_changed::selected_first;
use bald_macho_patch_snapshot::loading::Loading;
use bald_macho_patch_snapshot::providers::Providers;
use bald_macho_patch_snapshot::{FileRecord, MemberKind, MemberRecord, ObjectRecord, Snapshot};

fn member(defines: &str, linked: bool) -> MemberRecord {
    let mut providers = Providers::default();
    if !linked {
        providers.push(bald_input_fingerprint::probe_hash(defines.as_bytes()));
    }
    MemberRecord {
        name: format!("{defines}.o"),
        content: 0,
        loading: Loading::UNKNOWN,
        providers,
        kind: if linked {
            MemberKind::Linked(ObjectRecord { structure: None, sections: Vec::new() })
        } else {
            MemberKind::Unlinked { symbols: 0 }
        },
    }
}

/// A full link selects the old member left out for `_foo`, not a member
/// the archive gained that also defines it.
#[test]
fn a_gained_member_does_not_displace_an_unlinked_provider() {
    let snapshot = Snapshot {
        uuid: [0; 16],
        generation: [0; 16],
        unsigned_hashes: Vec::new(),
        direct_files: Vec::new(),
        debug_map: Default::default(),
        files: vec![FileRecord {
            path: "libx.a".into(),
            archive: true,
            members: vec![member("_used", true), member("_foo", false)],
        }],
    };
    let needed = ["_foo".to_owned()];
    let defines = ["_foo".to_owned(), "_bar".to_owned()];
    assert!(selected_first(&snapshot, &[], &defines, &needed).is_err());
    assert!(selected_first(&snapshot, &[], &defines[1..], &needed).is_ok());
    assert!(selected_first(&snapshot, &[], &defines, &["_bar".to_owned()]).is_ok());
}
