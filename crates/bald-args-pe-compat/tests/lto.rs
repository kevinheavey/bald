use bald_args_pe_compat::lto_option;
use bald_llvm_lto_types::Tuning;

#[test]
fn thin_lto_flags_preserve_paths_and_validate_remapping_grammar() {
    let mut tuning = Tuning::default();
    assert!(!lto_option("unrelated", None, &mut tuning).unwrap());
    assert!(tuning.thin_lto.is_none());
    lto_option("thinlto-index-only", Some("One.TXT"), &mut tuning).unwrap();
    lto_option("thinlto-emit-imports-files", None, &mut tuning).unwrap();
    lto_option("thinlto-prefix-replace", Some("Old;New;Native"), &mut tuning).unwrap();
    lto_option("thinlto-object-suffix-replace", Some(".OBJ;.bc"), &mut tuning).unwrap();
    let thin = tuning.thin_lto.as_ref().unwrap();
    assert!(thin.index_only.enabled() && thin.emit_imports);
    assert_eq!(thin.index_only.list().unwrap().to_str(), Some("One.TXT"));
    assert_eq!(thin.prefix_replace.as_deref(), Some("Old;New;Native"));
    assert_eq!(thin.suffix_replace.as_deref(), Some(".OBJ;.bc"));
    for (name, value) in [
        ("thinlto-prefix-replace", Some("missing-separator")),
        ("thinlto-object-suffix-replace", Some("a;b;c")),
        ("thinlto-emit-imports-files", Some("bad")),
    ] {
        assert!(lto_option(name, value, &mut tuning).is_err());
    }
    lto_option("thinlto-index-only", None, &mut tuning).unwrap();
    assert_eq!(tuning.thin_lto.as_ref().unwrap().index_only.list().unwrap().to_str(), Some("One.TXT"));
    lto_option("thinlto-index-only", Some(""), &mut tuning).unwrap();
    assert!(tuning.thin_lto.as_ref().unwrap().index_only.list().is_none());
}

#[test]
fn profiles_keep_their_spelling_and_generation_does_not_open_the_output() {
    let mut tuning = Tuning::default();
    lto_option("lto-cs-profile-file", Some("NewOutput.profraw"), &mut tuning).unwrap();
    lto_option("lto-cs-profile-generate", None, &mut tuning).unwrap();
    lto_option("lto-sample-profile", Some("Inputs/Samples.prof"), &mut tuning).unwrap();
    let profiles = tuning.profiles.as_ref().unwrap();
    assert!(profiles.generate_cs);
    assert_eq!(profiles.cs_profile.as_deref().unwrap().to_str(), Some("NewOutput.profraw"));
    assert_eq!(profiles.sample.as_deref().unwrap().to_str(), Some("Inputs/Samples.prof"));
    assert!(lto_option("lto-sample-profile", None, &mut tuning).is_err());
    assert!(lto_option("lto-cs-profile-generate", Some("bad"), &mut tuning).is_err());
}

#[cfg(kani)]
#[allow(dead_code, reason = "called by a Kani stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("valid ThinLTO index switches do not format diagnostics")
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(24)]
fn coff_bare_index_requests_and_empty_list_operands_are_distinct() {
    let mut tuning = Tuning::default();
    assert!(matches!(lto_option("thinlto-index-only", Some("A.lst"), &mut tuning), Ok(true)));
    let operand = match kani::any::<u8>() % 3 {
        0 => None,
        1 => Some(""),
        _ => Some("B.lst"),
    };
    assert!(matches!(lto_option("thinlto-index-only", operand, &mut tuning), Ok(true)));
    let thin = tuning.thin_lto.as_ref().unwrap();
    let expected = match operand {
        None => Some("A.lst"),
        Some("") => None,
        Some(_) => Some("B.lst"),
    };
    assert!(thin.index_only.enabled());
    assert_eq!(thin.index_only.list().map(|p| p.as_os_str().as_encoded_bytes()), expected.map(str::as_bytes));
    kani::cover!(operand.is_none(), "a bare COFF request follows a joined list");
    kani::cover!(operand == Some(""), "an empty COFF operand follows a joined list");
}
