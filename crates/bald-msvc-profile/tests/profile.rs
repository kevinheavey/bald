use bald_msvc_profile::{Mode, Options, Training};
use std::path::Path;

#[test]
fn direct_training_preserves_every_switch_through_the_companion() {
    let mut tags = std::collections::BTreeSet::new();
    for flags in 0..16 {
        let training = Training {
            counter32: flags & 1 != 0,
            exact: flags & 2 != 0,
            path: flags & 4 != 0,
            track_eh: flags & 8 != 0,
        };
        let args = [
            if training.counter32 { "CoUnTeR32" } else { "counter64" },
            if training.exact { "EXACT" } else { "noexact" },
            if training.path { "path" } else { "NoPath" },
            if training.track_eh { "trackeh" } else { "notrackeh" },
        ]
        .join(",");
        for name in ["genprofile", "fastgenprofile"] {
            let mode = Options::parse(name, Some(&args)).unwrap().mode;
            assert_eq!(mode, Mode::Train(training));
            assert_eq!(Mode::decode(mode.tag()), Some(mode));
        }
        assert!(tags.insert(Mode::Train(training).tag()));
    }
    for mode in [Mode::Optimize, Mode::Aggressive, Mode::Update] {
        assert!(tags.insert(mode.tag()));
        assert_eq!(Mode::decode(mode.tag()), Some(mode));
    }
    for (name, tag) in [("genprofile", b'i'), ("fastgenprofile", b'f'), ("useprofile", b'o')] {
        assert_eq!(Options::parse(name, None).unwrap().mode.tag(), tag);
    }
}

#[test]
fn embedded_paths_keep_their_spelling_and_reservations_are_independent() {
    let generate = Options::parse("genprofile", Some("memmax=56789,PgD=Test A=B.PgD,mEmMiN=1234")).unwrap();
    let use_it = Options::parse("useprofile", Some("aGgReSsIvE,pgd=Test A=B.PgD")).unwrap();
    assert_eq!(generate.memory, [Some(1234), Some(56789)]);
    assert_eq!(generate.database.as_deref(), Some(Path::new("Test A=B.PgD")));
    assert_eq!(use_it.database, generate.database);
    assert_eq!(use_it.mode, Mode::Aggressive);
    assert_eq!(Options::parse("fastgenprofile", Some("memmin=1")).unwrap().memory, [Some(1), None]);
}

#[test]
fn invalid_options_never_turn_into_an_ordinary_link() {
    for invalid in [
        "",
        "unknown",
        "PGD=",
        "pgd=a,pgd=b",
        "exact,,path",
        "counter32,counter64",
        "PATH,nopath",
        "exact,noexact",
        "trackeh,notrackeh",
        "aggressive",
        "memmax=4294967296",
        "memmin=-1",
        "memmin=5,memmax=4",
        "memmin=0,memmin=2",
    ] {
        assert!(Options::parse("genprofile", Some(invalid)).is_err(), "{invalid}");
    }
    for invalid in ["", "exact", "memmax=2", "aggressive,aggressive", "unknown=true"] {
        assert!(Options::parse("useprofile", Some(invalid)).is_err(), "{invalid}");
    }
}

#[test]
fn only_checked_switches_and_legacy_input_checks_need_the_training_record() {
    use bald_msvc_profile::{link_info, needs_link_info, validate_link_info};
    let record = link_info(&["/opt:ref", "-include:Entry", "/genprofile"], ["a b.obj"]).unwrap();
    for flag in ["/debug:full", "/useprofile", "/ltcg:pgupdate", "/ltcg:incremental", "/time", "--cache=0"] {
        assert!(!needs_link_info(&[flag]));
    }
    for flag in ["-OPT:REF", "/INCLUDE:Entry", "/LTCG:PGO", "/ltcg:pgoptimize"] {
        assert!(needs_link_info(&[flag]));
        validate_link_info(&record, &[flag], ["A B.OBJ"]).unwrap();
    }
    for flag in ["/entry:other", "/INCLUDE:missing", "/OPT:REF,ICF", "/incremental:no", "/nodefaultlib:libcmt"] {
        assert!(needs_link_info(&[flag]));
        assert!(validate_link_info(&record, &[flag], []).unwrap_err().starts_with("LNK1268"));
    }
    let mut damaged = record.clone();
    for end in 0..record.len() {
        assert!(validate_link_info(&record[..end], &[], []).is_err());
    }
    damaged[12..16].fill(255);
    assert!(validate_link_info(&damaged, &[], []).is_err());
}
