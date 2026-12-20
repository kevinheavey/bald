use bald_args_pe_compat::ignored;

const NAMES: [&str; 5] =
    ["clrthreadattribute", "clrimagetype", "clrsupportlasterror", "clrunmanagedcodecheck", "winmd"];

#[test]
fn reviewed_forms_match_the_compatibility_handler() {
    use std::collections::BTreeSet;

    let reviewed: BTreeSet<_> = include_str!("../../bald-driver-options/tests/data/coff-option-effects.txt")
        .lines()
        .filter_map(|line| line.split_once(' '))
        .filter(|(family, _)| matches!(*family, "clr-compatibility" | "windows-metadata"))
        .flat_map(|(_, forms)| forms.split_whitespace())
        .map(str::to_owned)
        .collect();
    let mut accepted = BTreeSet::new();
    for name in NAMES {
        if ignored(name, None) {
            accepted.insert(format!("+/{name}"));
        }
        if ignored(name, Some("arbitrary")) {
            accepted.insert(format!("+/{name}:"));
        } else if ignored(name, Some("no")) {
            accepted.insert(format!("+/{name}:no"));
        }
    }
    assert_eq!(reviewed, accepted);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn only_a_joined_ascii_no_suppresses_windows_metadata() {
    let bytes: [u8; 4] = kani::any();
    let length = usize::from(kani::any::<u8>() % 5);
    let Ok(text) = std::str::from_utf8(&bytes[..length]) else {
        return;
    };
    let value = kani::any::<bool>().then_some(text);
    let disables_metadata = value.is_some() && matches!(text.as_bytes(), [b'N' | b'n', b'O' | b'o']);
    assert_eq!(ignored("winmd", value), disables_metadata);
    kani::cover!(disables_metadata);
    kani::cover!(value == Some(""));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(22)]
fn clr_compatibility_distinguishes_bare_keys_from_joined_values() {
    let index = usize::from(kani::any::<u8>() % 4);
    let value = match kani::any::<Option<bool>>() {
        None => None,
        Some(false) => Some(""),
        Some(true) => Some("STA"),
    };
    assert_eq!(ignored(NAMES[index], value), index == 3 || value.is_some());
    kani::cover!(index == 3 && value.is_none());
    kani::cover!(index == 0 && value == Some(""));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(21)]
fn ignored_native_linker_switches_keep_their_bare_and_joined_forms_distinct() {
    let bare = [
        "ignoreidl",
        "throwingnew",
        "editandcontinue",
        "fastfail",
        "kernel",
        "pdbcompress",
        "emitpogophaseinfo",
        "nocoffgrpinfo",
        "noexp",
        "novcfeature",
    ];
    let joined = ["errorreport", "idlout", "ilk", "maxilksize", "tlbid", "tlbout", "guardsym"];
    let both = ["ltcg", "assemblydebug"];
    let key = usize::from(kani::any::<u8>());
    let (name, accepts_bare, accepts_value) = match kani::any::<u8>() % 3 {
        0 => (bare[key % bare.len()], true, false),
        1 => (joined[key % joined.len()], false, true),
        _ => (both[key % both.len()], true, true),
    };
    let value = match kani::any::<Option<bool>>() {
        None => None,
        Some(false) => Some(""),
        Some(true) => Some("native"),
    };
    assert_eq!(ignored(name, value), if value.is_some() { accepts_value } else { accepts_bare });
    kani::cover!(name == "errorreport" && value.is_none());
    kani::cover!(name == "assemblydebug" && value == Some(""));
}

#[test]
fn mingw_action_distinguishes_a_translation_from_the_same_forwarded_word() {
    use bald_args_pe_compat::{MingwAction, mingw_action};
    let mut pe = bald_args_pe::PeArgs::default();
    let word = "/delayload:user32.dll";
    for (arg, next, expected) in [
        ("--delayload=user32.dll", None, MingwAction::Translated(word.into())),
        ("-delayload", Some("user32.dll"), MingwAction::Translated(word.into())),
        ("--Xlink=/delayload:user32.dll", None, MingwAction::Xlink(word.into())),
        ("-Xlink", Some(word), MingwAction::Xlink(word.into())),
        ("--Xlink=", None, MingwAction::Handled),
        ("--guard-cf", None, MingwAction::Handled),
        ("--no-guard-longjmp", None, MingwAction::Handled),
        ("--functionpadmin", None, MingwAction::Translated("/functionpadmin".into())),
    ] {
        let mut operands = next.into_iter();
        let action = mingw_action(arg, true, || Some(operands.next().expect("unexpected read")), &mut pe).unwrap();
        assert_eq!(action, Some(expected), "{arg}");
        assert_eq!(operands.next(), None, "{arg}");
    }
    assert_eq!(pe.mingw_guard, (Some(true), Some(false)));
    assert!(mingw_action("--Xlink", true, || None, &mut pe).is_err());
    assert_eq!(mingw_action("-Xlink", false, || panic!(), &mut pe).unwrap(), None);
}
