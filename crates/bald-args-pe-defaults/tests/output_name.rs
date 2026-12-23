#![cfg(unix)]

use bald_args_common::InputKind;
use bald_args_pe_defaults::apply;
use bald_args_state::ParseState;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// Every kind of link with a native name and a text name in either order.
#[test]
fn first_object_and_explicit_out_determine_image_and_import_library_names() {
    for case in 0..32 {
        let [native_first, dll, driver, explicit, no_implib] = std::array::from_fn(|bit| case >> bit & 1 != 0);
        let mut state = ParseState::default();
        let native = state.input.input::<true>(InputKind::NativeFile(OsStr::from_bytes(b"d/n\xff.obj").into()));
        let text = state.input.input::<true>(InputKind::File("d/text.obj".into()));
        state.input.inputs = if native_first { vec![native, text] } else { vec![text, native] };
        if dll {
            state.common.mode.set_platform_shared::<true>();
        }
        state.pe.driver = driver;
        state.pe.no_implib = no_implib;
        if explicit {
            state.common.args.output = "d/chosen.bin".into();
            state.common.args.output_explicit = true;
        }
        apply(&mut state);

        let stem: &[u8] = match (explicit, native_first) {
            (true, _) => b"d/chosen",
            (false, true) => b"n\xff",
            (false, false) => b"text",
        };
        let extension = match (explicit, dll, driver) {
            (true, ..) => ".bin",
            (false, true, _) => ".dll",
            (false, false, true) => ".sys",
            (false, false, false) => ".exe",
        };
        let named = |extension: &str| [stem, extension.as_bytes()].concat();
        assert_eq!(state.common.args.output.as_os_str().as_bytes(), named(extension), "{case}");
        let library = state.pe.out_implib.as_deref().map(|path| path.as_os_str().as_bytes().to_owned());
        assert_eq!(library, (dll && !no_implib).then(|| named(".lib")), "{case}");
    }
}

#[test]
fn leading_dot_output_yields_the_lld_link_import_library() {
    let mut state = ParseState::default();
    state.common.args.output = ".a".into();
    state.common.args.output_explicit = true;
    state.common.mode.set_platform_shared::<true>();
    state.pe.lld_link = true;
    apply(&mut state);
    assert_eq!(state.common.args.output, Path::new(".a"));
    assert_eq!(state.pe.out_implib.as_deref(), Some(Path::new(".lib")));
}
