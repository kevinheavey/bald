#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

// This fixture uses one directory and one object extension. Preserve all
// bytes between them, including the byte that cannot be converted to UTF-8.
#[cfg_attr(kani, allow(dead_code, reason = "called by the Kani stub"))]
fn object_stem(path: &Path) -> Option<&OsStr> {
    let filename = path.as_os_str().as_bytes().strip_prefix(b"d/").unwrap();
    Some(OsStr::from_bytes(filename.strip_suffix(b".obj").unwrap()))
}

#[cfg_attr(kani, allow(dead_code, reason = "called by the Kani stub"))]
fn import_library_name<S: AsRef<OsStr>>(path: &Path, extension: S) -> PathBuf {
    assert_eq!(extension.as_ref(), "lib");
    let library: &[u8] = match path.as_os_str().as_bytes() {
        b"n\xff.dll" => b"n\xff.lib",
        b"text.dll" => b"text.lib",
        b"d/chosen.bin" => b"d/chosen.lib",
        _ => panic!("unexpected import-library source name"),
    };
    OsStr::from_bytes(library).into()
}

#[cfg(kani)]
#[allow(dead_code, reason = "called by the Kani stub")]
fn unexpected_definition_read<P: AsRef<Path>>(_: P) -> std::io::Result<Vec<u8>> {
    panic!("no module-definition file was passed")
}

#[test]
fn fixture_path_models_agree_with_std() {
    for bytes in [b"d/n\xff.obj".as_slice(), b"d/text.obj"] {
        let path = Path::new(OsStr::from_bytes(bytes));
        assert_eq!(object_stem(path), path.file_stem());
    }
    for bytes in [b"n\xff.dll".as_slice(), b"text.dll", b"d/chosen.bin"] {
        let path = Path::new(OsStr::from_bytes(bytes));
        assert_eq!(import_library_name(path, "lib"), path.with_extension("lib"));
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::path::Path::file_stem, object_stem)]
#[kani::stub(std::path::Path::with_extension, import_library_name)]
#[kani::stub(std::fs::read, unexpected_definition_read)]
#[kani::unwind(14)]
fn first_object_and_explicit_out_determine_pe_image_and_import_library_names() {
    use bald_args_common::InputKind;
    use bald_args_state::ParseState;
    use std::mem::ManuallyDrop;
    let mut state = ManuallyDrop::new(ParseState::default());
    let (native_first, dll, driver, explicit, no_implib): (bool, bool, bool, bool, bool) = kani::any();
    let native = state.input.input(InputKind::NativeFile(OsStr::from_bytes(b"d/n\xff.obj").into()), true);
    let text = state.input.input(InputKind::File("d/text.obj".into()), true);
    state.input.inputs = if native_first { vec![native, text] } else { vec![text, native] };
    state.common.mode.set_platform_shared(dll);
    state.pe.driver = driver;
    state.pe.no_implib = no_implib;
    if explicit {
        state.common.output = "d/chosen.bin".into();
        state.common.output_explicit = true;
    }

    bald_args_pe_defaults::apply(&mut state);

    let image: &[u8] = match (explicit, native_first, dll, driver) {
        (true, ..) => b"d/chosen.bin",
        (false, true, true, _) => b"n\xff.dll",
        (false, true, false, true) => b"n\xff.sys",
        (false, true, false, false) => b"n\xff.exe",
        (false, false, true, _) => b"text.dll",
        (false, false, false, true) => b"text.sys",
        (false, false, false, false) => b"text.exe",
    };
    assert_eq!(state.common.output.as_os_str().as_bytes(), image);
    if dll && !no_implib {
        let library: &[u8] = if explicit {
            b"d/chosen.lib"
        } else if native_first {
            b"n\xff.lib"
        } else {
            b"text.lib"
        };
        assert_eq!(state.pe.out_implib.as_deref().unwrap().as_os_str().as_bytes(), library);
    } else {
        assert!(state.pe.out_implib.is_none());
    }
    kani::cover!(native_first && !explicit && dll && !no_implib);
    kani::cover!(native_first && !explicit && driver && !dll);
    kani::cover!(native_first && explicit && dll && !no_implib);
    kani::cover!(!native_first && !explicit && dll && no_implib);
}
