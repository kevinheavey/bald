use bald_macho_driver_paths::Search;
use bald_macho_dylib::ExternalStub;
use bald_macho_dylib_search::find_outside_stub;
use std::path::{Path, PathBuf};

fn probe(install: &str, available: &[&str]) -> (ExternalStub, Vec<PathBuf>) {
    let roots = [PathBuf::from("sdk")];
    let search = Search {
        missing: None,
        syslibroot: &roots,
        dylibs_first: true,
        archives_only: false,
        no_defaults: false,
        print: false,
    };
    let mut misses = Vec::new();
    let result = find_outside_stub(install, (&["user".into()], &["frameworks".into()]), &search, &roots, |p| {
        let found = available.iter().any(|candidate| p == Path::new(candidate));
        if !found {
            misses.push(p.to_owned());
        }
        found
    });
    (result, misses)
}

#[test]
fn only_explicit_directories_override_an_inline_document() {
    let install = "/custom/libA.dylib";
    let sdk = "sdk/usr/lib/libA.tbd";
    let user = "user/libA.dylib";
    let (result, misses) = probe(install, &[sdk, user]);
    assert_eq!(result, ExternalStub::UserDirectory(user.into()));
    assert!(result.overrides_inline());
    assert_eq!(misses, [PathBuf::from("user/libA.tbd")]);
    let (result, misses) = probe(install, &[sdk]);
    assert_eq!(result, ExternalStub::Fallback(sdk.into()));
    assert!(!result.overrides_inline());
    assert_eq!(misses, ["user/libA.tbd", user, "user/libA.so"].map(PathBuf::from));
    let fw = "frameworks/A.framework/A.tbd";
    assert_eq!(probe("/System/Library/Frameworks/A.framework/A", &[fw]).0, ExternalStub::UserDirectory(fw.into()));
}

#[test]
fn install_name_fallback_and_misses_keep_probe_order() {
    let install = "/custom/libA.dylib";
    let fallback = "sdk/custom/libA.tbd";
    let (result, mut misses) = probe(install, &[fallback]);
    assert_eq!(result, ExternalStub::Fallback(fallback.into()));
    let (missing, all) = probe(install, &[]);
    assert_eq!(missing, ExternalStub::Missing);
    assert_eq!(missing.path(), None);
    assert!(!missing.overrides_inline());
    misses.extend([PathBuf::from(fallback), PathBuf::from("sdk/custom/libA.dylib")]);
    assert_eq!(all, misses);
    assert!(size_of::<ExternalStub>() <= size_of::<(Option<PathBuf>, bool)>());
}
