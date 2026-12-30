use bald_macho_tbd_policy::target;

#[test]
fn exemptions_preserve_cpu_and_implicit_ownership() {
    for (wanted, candidate, name, implicit, expected) in [
        ("arm64-ios", "arm64-macos", "/usr/lib/system/libsystem_kernel.dylib", false, true),
        ("arm64-ios", "x86_64-macos", "/usr/lib/system/libsystem_kernel.dylib", false, false),
        ("arm64-ios", "arm64-macos", "/usr/lib/system/libsystem_other.dylib", true, false),
        ("arm64-maccatalyst", "arm64-macos", "/dep", false, false),
        ("arm64-maccatalyst", "arm64-macos", "/dep", true, true),
        ("arm64-maccatalyst", "arm64-ios", "/dep", true, false),
        ("arm64-maccatalyst", "x86_64-macos", "/dep", true, false),
    ] {
        assert_eq!(target(wanted, candidate, name, implicit), expected, "{wanted} {candidate} {name} {implicit}");
    }
}
