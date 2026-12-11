use std::fs;
use std::path::Path;

use serde_json::json;

use super::super::evaluate;

struct Workspace(tempfile::TempDir);

impl Workspace {
    fn new() -> Self {
        let workspace = Self(tempfile::tempdir().unwrap());
        for (name, text) in [
            ("Cargo.toml", "[workspace]\nmembers = ['crates/example']\n"),
            ("Cargo.lock", "version = 4\n"),
            ("rust-toolchain.toml", "[toolchain]\nchannel = 'stable'\n"),
            ("crates/example/Cargo.toml", "[package]\nname = 'example'\n"),
            ("crates/example/src/lib.rs", "pub fn value() -> u8 { 1 }\n"),
            ("crates/example/tests/integration.rs", "ignored by release builds\n"),
            ("third-party/rayon-core/Cargo.toml", "[package]\nname = 'rayon-core'\n"),
            ("third-party/rayon-core/src/lib.rs", "pub fn rayon() {}\n"),
            ("third-party/rayon/Cargo.toml", "[package]\nname = 'bald-rayon'\n"),
            ("third-party/rayon/src/lib.rs", "pub fn rayon() {}\n"),
        ] {
            workspace.write(name, text);
        }
        workspace
    }

    fn path(&self) -> &Path {
        self.0.path()
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.path().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn keys(&self, rustc: &str, cargo: &str) -> (String, String) {
        let result = evaluate(
            r#"from pathlib import Path
keys = load_script("pgo-source-key.py")
root, rustc, cargo = data
rustc, cargo = rustc.encode(), cargo.encode()
result = [keys.source_key(Path(root), rustc, cargo), keys.toolchain_key(rustc, cargo)]"#,
            json!([self.path(), rustc, cargo]),
        );
        serde_json::from_value(result).unwrap()
    }

    fn source_key(&self) -> String {
        self.keys("rustc one", "cargo one").0
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn source_key_tracks_release_sources_manifests_vendored_crates_and_profile_storage() {
    for (name, replacement) in [
        ("crates/example/src/lib.rs", "pub fn value() -> u8 { 2 }\n"),
        ("Cargo.toml", "[workspace]\nmembers = []\n"),
        ("third-party/rayon-core/src/lib.rs", "pub fn changed() {}\n"),
        ("third-party/rayon/src/lib.rs", "pub fn changed() {}\n"),
        ("scripts/pgo-storage.py", "# revised profile materialization\n"),
    ] {
        let workspace = Workspace::new();
        let original = workspace.source_key();
        workspace.write(name, replacement);
        assert_ne!(workspace.source_key(), original, "{name}");
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn source_key_excludes_non_release_files() {
    let workspace = Workspace::new();
    let original = workspace.source_key();
    workspace.write("README.md", "new documentation\n");
    workspace.write("crates/example/tests/integration.rs", "new test\n");
    assert_eq!(workspace.source_key(), original);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn source_and_toolchain_keys_track_their_inputs() {
    let workspace = Workspace::new();
    let (source, toolchain) = workspace.keys("rustc one", "cargo one");
    workspace.write("crates/example/src/lib.rs", "pub fn changed() {}\n");
    let (updated, same_toolchain) = workspace.keys("rustc one", "cargo one");
    assert_ne!(updated, source);
    assert_eq!(same_toolchain, toolchain);
    let (new_rustc_source, new_rustc) = workspace.keys("rustc two", "cargo one");
    assert_ne!(new_rustc_source, updated);
    assert_ne!(new_rustc, toolchain);
    assert_ne!(workspace.keys("rustc one", "cargo two").1, toolchain);
}
