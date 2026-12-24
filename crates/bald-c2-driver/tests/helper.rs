//! A helper that leaves a process behind does not keep the link waiting,
//! although that process holds the helper's output open.
#![cfg(target_os = "linux")]
use anyhow::Result;
use bald_c2_inputs::resolver::{Originals, Resolver};
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;

struct Libraries;
impl Resolver for Libraries {
    fn originals(&self) -> Option<Originals<'_>> {
        None
    }
    fn stage_companion(&mut self, _: &Path) -> Result<()> {
        Ok(())
    }
    fn libraries(&mut self, request: &[u8]) -> Result<Vec<u8>> {
        assert_eq!(request, b"names");
        Ok(b"answer".to_vec())
    }
}

/// The error of a link whose helper runs `script`.
fn failure(manifest: &[u8], script: &str) -> String {
    let dir = tempfile::tempdir().unwrap();
    let helper = dir.path().join("helper.sh");
    let script = format!("#!/bin/sh\nsleep 600 &\necho $! >sleeper\n{script}\nexit 3\n");
    std::fs::write(&helper, script).unwrap();
    std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let result = bald_c2_driver::generate(dir.path(), manifest, Some(&helper), false, &mut Libraries, &mut |_| {});
    let sleeper = std::fs::read_to_string(dir.path().join("sleeper")).unwrap();
    assert!(std::process::Command::new("kill").arg(sleeper.trim()).status().unwrap().success());
    result.err().unwrap().to_string()
}

#[test]
fn a_process_left_behind_does_not_hold_back_the_result() {
    let error = failure(b"BC25", "echo first; echo last >&2");
    assert!(error.ends_with("(exit status: 3): first\nlast\n"), "{error}");
}

#[test]
fn library_requests_are_answered_beside_a_process_left_behind() {
    let error = failure(
        b"BC26",
        "echo first; printf names >request.c2; printf '\\nBC26-request\\n'
         [ \"$(head -c 1)\" = + ] && cat response.c2 && echo && echo last",
    );
    assert!(error.ends_with("(exit status: 3): first\nanswer\nlast\n"), "{error}");
}
