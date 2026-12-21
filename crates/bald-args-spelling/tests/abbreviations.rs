use bald_args_spelling::{EmulationOptions, gnu_abbreviation_target};

fn expand(word: &str, extras: &[&str], emulation: EmulationOptions) -> Result<Option<String>, String> {
    gnu_abbreviation_target(word, extras.iter().copied(), emulation)
}

#[test]
fn two_dashes_can_resolve_an_ambiguous_first_pass() {
    let target = EmulationOptions::Unknown;
    // Both force-* spellings match in the first pass. Only format matches in the second.
    assert_eq!(expand("-for", &[], target), Err("option `-for` is ambiguous".into()));
    assert_eq!(expand("--for=a=b", &[], target).unwrap().as_deref(), Some("--format=a=b"));
    // A unique first-pass name takes precedence over the matching two-dash output option.
    assert_eq!(expand("--out", &[], target).unwrap().as_deref(), Some("--out-implib"));
    assert_eq!(expand("--outp", &[], target).unwrap().as_deref(), Some("--output"));
    assert_eq!(expand("-outp", &[], target).unwrap(), None);
}

#[test]
fn exact_matches_veto_expansion_and_equal_spellings_do_not_conflict() {
    let target = EmulationOptions::Other;
    let extras = ["file-α", "file-α"];
    assert_eq!(expand("--file-α", &extras, target).unwrap(), None);
    assert_eq!(expand("--file-=x=y", &extras, target).unwrap().as_deref(), Some("--file-α=x=y"));
    assert!(expand("--file-", &["file-α", "file-β"], target).is_err());
    assert_eq!(expand("--format", &["formats"], target).unwrap(), None);
    assert_eq!(expand("--versio", &["versio"], target).unwrap(), None);
    assert_eq!(expand("--relax-g", &["relax-gp"], target).unwrap().as_deref(), Some("--relax-gp"));
}

#[test]
fn target_visibility_applies_only_to_builtin_spellings() {
    use EmulationOptions::{Arm, Other, Riscv, Unknown, X86};
    for (prefix, full, owner) in [
        ("--relax-g", "relax-gp", Riscv),
        ("--stub-g", "stub-group-size", Arm),
        ("--ld-gene", "ld-generated-unwind-info", X86),
    ] {
        for target in [Unknown, Arm, Riscv, X86, Other] {
            let allowed = target == owner || target == Unknown && owner != Riscv;
            assert_eq!(expand(prefix, &[], target).unwrap(), allowed.then(|| format!("--{full}")));
            assert_eq!(expand(prefix, &[full], target).unwrap(), Some(format!("--{full}")));
        }
    }
}
