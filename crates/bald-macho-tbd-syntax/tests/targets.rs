use bald_macho_tbd_syntax::{matches_legacy_platform, matches_platform, matches_target};

#[test]
fn qualified_targets_and_legacy_platforms() {
    assert!(matches_target("arm64-macos", "arm64-macos"));
    assert!(!matches_target("arm64-macos", "arm64-ios"));
    assert!(!matches_target("arm64-ios", "arm64-ios-simulator"));
    assert!(matches_target("x86_64-macos", "x86_64"));
    assert!(matches_platform("macos", "macosx"));
    assert!(matches_platform("macos", "zippered"));
    assert!(matches_platform("maccatalyst", "zippered"));
    assert!(!matches_platform("ios-simulator", "ios"));
    assert!(!matches_platform("macos", "ios"));
    for platform in ["ios", "tvos", "watchos"] {
        assert!(!matches_legacy_platform(&format!("arm64-{platform}-simulator"), platform));
        assert!(matches_legacy_platform(&format!("x86_64-{platform}-simulator"), platform));
        assert!(!matches_legacy_platform(&format!("x86_64-{platform}"), platform));
    }
}

#[test]
fn cpu_subtypes_are_abi_compatible_in_both_directions() {
    for (base, subtype) in [("arm64", "arm64e"), ("arm64", "arm64e.x1"), ("x86_64", "x86_64h")] {
        for (requested, candidate) in [(base, subtype), (subtype, base)] {
            assert!(matches_target(&format!("{requested}-macos"), &format!("{candidate}-macos")));
            assert!(!matches_target(&format!("{requested}-macos"), &format!("{candidate}-ios")));
        }
    }
    assert!(!matches_target("arm64-macos", "x86_64h-macos"));
    assert!(!matches_target("arm64-macos", "arm64e.x2-macos"));
    assert!(!matches_target("arm64-macos", "bald_unknown_arch-macos"));
}
