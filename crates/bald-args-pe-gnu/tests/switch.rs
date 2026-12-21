use bald_args_pe_gnu::switch::{Action, inspect};
use bald_driver_options::Driver;

#[test]
fn early_exits_precede_driver_validation_and_match_whole_words() {
    for d in [Driver::Coff, Driver::Macho, Driver::Native, Driver::Gnu] {
        for word in ["-flavor", "--flavor"] {
            assert_eq!(inspect(d, word, false, true), Action::LateFlavor);
        }
        for word in ["--personality", "--personality=", "--personality=ld.lld"] {
            assert_eq!(inspect(d, word, false, false), Action::RemovedPersonality);
        }
        for word in ["--icf", "--spare-program-headers"] {
            assert_eq!(inspect(d, word, true, false), Action::JoinNext);
            assert_ne!(inspect(d, word, false, false), Action::JoinNext);
        }
        for word in ["--flavor=ld", "--personalityX", "--icf=all", "--spare-program-headers=3"] {
            assert!(!matches!(
                inspect(d, word, true, false),
                Action::LateFlavor | Action::RemovedPersonality | Action::JoinNext
            ));
        }
    }
}

#[test]
fn bare_driver_exceptions_do_not_claim_joined_values() {
    for (d, bare, special, joined) in
        [(Driver::Macho, "-y", Action::ObsoleteY, "-ysymbol"), (Driver::Mingw, "-O", Action::IgnoreO, "-O2")]
    {
        assert_eq!(inspect(d, bare, false, false), special);
        assert!(matches!(inspect(d, joined, false, false), Action::Accepted { .. }));
    }
    assert_eq!(inspect(Driver::Macho, "-i", false, false), Action::UndocumentedI);
    for word in ["/SuMmArY", "-SUMMARY"] {
        assert_eq!(inspect(Driver::Coff, word, false, false), Action::Summary);
        assert_ne!(inspect(Driver::Native, word, false, false), Action::Summary);
    }
    assert_eq!(inspect(Driver::Coff, "/not-an-option", false, false), Action::Unknown);
}

#[test]
fn ignore_only_the_intended_relink_tokens() {
    for (word, expected) in [
        ("--stats", true),
        ("-stats", true),
        ("-print_statistics", true),
        ("--no-fork", true),
        ("-plugin-opt=-fresolution=é", true),
        ("-plugin-opt=-fresolution", false),
        ("--stats=1", false),
    ] {
        for syntax in [true, false] {
            let Action::Accepted { ignore_in_relink, probe_gnu, .. } = inspect(Driver::Native, word, false, syntax)
            else {
                panic!("{word}")
            };
            assert_eq!(ignore_in_relink, expected, "{word}");
            assert_ne!(probe_gnu, syntax, "{word}");
        }
    }
}
