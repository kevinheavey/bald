#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

// Both object inputs sit under d/. Compare the modeled operations against
// their production implementations for every path and extension used below.
#[cfg_attr(kani, allow(dead_code, reason = "called by the Kani stub"))]
fn object_file_name(path: &Path) -> Option<&OsStr> {
    Some(OsStr::from_bytes(path.as_os_str().as_bytes().strip_prefix(b"d/").unwrap()))
}

#[cfg_attr(kani, allow(dead_code, reason = "called by the Kani stub"))]
fn fixture_extension(path: &Path, ext: &str) -> PathBuf {
    let name: &[u8] = match (path.as_os_str().as_bytes(), ext) {
        (b"n\xff.obj", "exe") => b"n\xff.exe",
        (b"n\xff.obj", "sys") => b"n\xff.sys",
        (b"n\xff.obj", "dll") => b"n\xff.dll",
        (b"text.obj", "exe") => b"text.exe",
        (b"text.obj", "sys") => b"text.sys",
        (b"text.obj", "dll") => b"text.dll",
        (b"n\xff.dll", "lib") => b"n\xff.lib",
        (b"text.dll", "lib") => b"text.lib",
        (b"d/chosen.bin", "lib") => b"d/chosen.lib",
        _ => panic!("unexpected name or extension"),
    };
    OsStr::from_bytes(name).into()
}

#[cfg(kani)]
#[allow(dead_code, reason = "called by the Kani stub")]
fn unexpected_definition_read<P: AsRef<Path>>(_: P) -> std::io::Result<Vec<u8>> {
    panic!("no module-definition file was passed")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called by the Kani stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("both input paths have a filename");
}

#[test]
fn fixture_path_models_agree_with_production() {
    for bytes in [b"d/n\xff.obj".as_slice(), b"d/text.obj"] {
        let path = Path::new(OsStr::from_bytes(bytes));
        let leaf = Path::new(path.file_name().unwrap());
        assert_eq!(object_file_name(path), path.file_name());
        for ext in ["exe", "sys", "dll"] {
            assert_eq!(fixture_extension(leaf, ext), bald_args_pe::coff_output_with_extension(leaf, ext));
        }
    }
    for bytes in [b"n\xff.dll".as_slice(), b"text.dll", b"d/chosen.bin"] {
        let path = Path::new(OsStr::from_bytes(bytes));
        assert_eq!(fixture_extension(path, "lib"), bald_args_pe::coff_output_with_extension(path, "lib"));
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::path::Path::file_name, object_file_name)]
#[kani::stub(bald_args_pe::coff_output_with_extension, fixture_extension)]
#[kani::stub(std::fs::read, unexpected_definition_read)]
#[kani::unwind(14)]
fn first_object_and_explicit_out_determine_pe_image_and_import_library_names() {
    use bald_args_common::InputKind;
    use bald_args_state::ParseState;
    use std::mem::ManuallyDrop;
    let mut state = ManuallyDrop::new(ParseState::default());
    let (native_first, dll, driver, explicit, no_implib): (bool, bool, bool, bool, bool) = kani::any();
    let native = state.input.input::<true>(InputKind::NativeFile(OsStr::from_bytes(b"d/n\xff.obj").into()));
    let text = state.input.input::<true>(InputKind::File("d/text.obj".into()));
    state.input.inputs = if native_first { vec![native, text] } else { vec![text, native] };
    if dll {
        state.common.mode.set_platform_shared::<true>();
    } else {
        state.common.mode.set_platform_shared::<false>();
    }
    state.pe.driver = driver;
    state.pe.no_implib = no_implib;
    if explicit {
        state.common.args.output = "d/chosen.bin".into();
        state.common.args.output_explicit = true;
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
    assert!(state.common.args.output.as_os_str().as_bytes() == image);
    if dll && !no_implib {
        let library: &[u8] = if explicit {
            b"d/chosen.lib"
        } else if native_first {
            b"n\xff.lib"
        } else {
            b"text.lib"
        };
        assert!(state.pe.out_implib.as_deref().unwrap().as_os_str().as_bytes() == library);
    } else {
        assert!(state.pe.out_implib.is_none());
    }
    kani::cover!(native_first && !explicit && dll && !no_implib);
    kani::cover!(native_first && !explicit && driver && !dll);
    kani::cover!(native_first && explicit && dll && !no_implib);
    kani::cover!(!native_first && !explicit && dll && no_implib);
}
