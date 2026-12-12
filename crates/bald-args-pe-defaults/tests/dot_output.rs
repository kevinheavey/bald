#![cfg(unix)]

use std::ffi::OsStr;
use std::path::{Path, PathBuf};

#[cfg_attr(kani, allow(dead_code, reason = "called by the Kani stub"))]
fn rust_extension_for_dot_a<S: AsRef<OsStr>>(path: &Path, extension: S) -> PathBuf {
    assert_eq!(path.as_os_str(), ".a");
    assert_eq!(extension.as_ref(), "lib");
    ".a.lib".into()
}

#[test]
fn rust_dot_a_model_agrees_with_std() {
    let path = Path::new(".a");
    assert_eq!(rust_extension_for_dot_a(path, "lib"), path.with_extension("lib"));
}

// No definition is consulted for an explicit output. File access would be
// outside this fixture.
#[cfg(kani)]
#[allow(dead_code, reason = "called by the Kani stub")]
fn unexpected_read<P: AsRef<std::path::Path>>(_: P) -> std::io::Result<Vec<u8>> {
    panic!("unexpected definition read");
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::path::Path::with_extension, rust_extension_for_dot_a)]
#[kani::stub(std::fs::read, unexpected_read)]
#[kani::unwind(9)]
fn leading_dot_output_yields_the_lld_link_import_library() {
    use bald_args_pe_defaults::apply;
    use bald_args_state::ParseState;
    use std::mem::ManuallyDrop;
    use std::os::unix::ffi::OsStrExt;
    let mut state = ManuallyDrop::new(ParseState::default());
    state.common.args.output = ".a".into();
    state.common.args.output_explicit = true;
    state.common.mode.set_platform_shared::<true>();
    state.pe.lld_link = true;
    apply(&mut state);
    assert_eq!(state.common.args.output.as_os_str().as_bytes(), b".a");
    assert_eq!(state.pe.out_implib.as_deref().unwrap().as_os_str().as_bytes(), b".lib");
}
