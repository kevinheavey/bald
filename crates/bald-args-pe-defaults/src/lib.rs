use bald_args_state::IcfRequest;
pub mod gnu;

use bald_args_common::{IcfArg, InputKind};
use bald_args_pe::{PeArgs, coff_output_with_extension};
use bald_args_state::ParseState;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

/// For an lld-link-style link, before side-output paths are derived from the
/// output's: without `/OUT`, the output is named after a `/DEF` file's
/// `LIBRARY` or `NAME`, or else after the first input that is not a `/DEF`
/// file, in the working directory (`dir/main.obj` links `main.exe`, or
/// `main.sys` with `/DRIVER`), and a DLL gets an import library beside it
/// unless `/NOIMPLIB` is given.
pub fn apply(state: &mut ParseState<'_>) {
    if !state.common.args.output_explicit {
        if let Some(name) = definition_output(state) {
            state.common.args.output = name;
        } else if let Some(first) = state.input.inputs.iter().find_map(|input| {
            match &input.kind {
                InputKind::File(path) => Some(Path::new(path.as_ref())),
                InputKind::NativeFile(path) => Some(path.as_path()),
                InputKind::ScriptFile(file) => Some(file.path.as_path()),
                InputKind::Lib(_) | InputKind::Framework(_) => None,
            }
            .filter(|path| !state.pe.definitions.iter().any(|definition| definition == *path))
        }) {
            state.common.args.output =
                image_name(first.file_name().unwrap_or_default(), state.common.mode.shared(), state.pe.driver);
        }
    }
    default_import_library(&mut state.pe, state.common.mode.shared(), &state.common.args.output);
}

/// The image named after the file name of its first input, in the working directory.
fn image_name(first: &OsStr, shared: bool, driver: bool) -> PathBuf {
    let extension = match (shared, driver) {
        (true, _) => "dll",
        (false, true) => "sys",
        (false, false) => "exe",
    };
    coff_output_with_extension(Path::new(first), extension)
}

fn default_import_library(pe: &mut PeArgs, shared: bool, image: &Path) {
    if shared && !pe.lld_mingw && !pe.no_implib && pe.out_implib.is_none() {
        pe.out_implib = Some(coff_output_with_extension(image, "lib"));
    }
}

/// The output name a `/DEF` file's `LIBRARY` or `NAME` gives. A file that
/// cannot be read or parsed gives none here; loading it reports why.
fn definition_output(state: &ParseState<'_>) -> Option<std::path::PathBuf> {
    let path = state.pe.definitions.first()?;
    let data = std::fs::read(bald_chroot::resolve(state.common.args.chroot.as_deref(), path)).ok()?;
    let source = path.display().to_string();
    let definition = bald_pe_definition::parse_module_definition(&source, &data, !state.pe.lld_link).ok()?;
    let name: Vec<u8> = definition.output_name()?.into();
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        Some(std::ffi::OsString::from_vec(name).into())
    }
    #[cfg(not(unix))]
    Some(String::from_utf8(name).ok()?.into())
}

/// `/OPT` choices the command line left open. `/PROFILE` turns REF on and
/// ICF off. lld-link and link.exe otherwise default to REF unless /DEBUG,
/// and to ICF with REF.
pub fn optimization(state: &mut ParseState<'_>, explicit_ref: bool, explicit_icf: bool) {
    if state.pe.profile {
        if !explicit_ref {
            state.elf_layout.args.gc_sections = true;
        }
        if !explicit_icf {
            state.common.icf = IcfRequest::Mode(IcfArg::None);
        }
    } else if state.pe.lld_link && !state.elf_link.args.incremental {
        // lld-link and link.exe: /OPT:REF unless /DEBUG, and /OPT:ICF with
        // REF. Bald's /INCREMENTAL keeps everything for later edits.
        if !explicit_ref {
            state.elf_layout.args.gc_sections = !state.pe.debug_keep_sections;
        }
        if !explicit_icf && state.elf_layout.args.gc_sections {
            state.common.icf = IcfRequest::Mode(IcfArg::All);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leading_dot_starts_the_extension_for_the_image_and_import_library() {
        let mut state = ParseState::default();
        state.pe.lld_link = true;
        state.common.mode.set_platform_shared::<true>();
        state.input.push_file("input.dir/.obj");
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new(".dll"));
        assert_eq!(state.pe.out_implib.as_deref(), Some(Path::new(".lib")));

        state.common.args.output = "out.dir/.api".into();
        state.common.args.output_explicit = true;
        state.pe.out_implib = None;
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new("out.dir/.api"));
        assert_eq!(state.pe.out_implib.as_deref(), Some(Path::new("out.dir/.lib")));
    }

    #[cfg(unix)]
    #[test]
    fn native_first_input_names_both_dll_and_import_library() {
        use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

        let mut state = ParseState::default();
        let native = OsStr::from_bytes(b"dir/first.\xff.obj");
        state.input.push(InputKind::NativeFile(native.into()));
        state.input.push_file("second.obj");
        state.common.mode.set_platform_shared::<true>();
        apply(&mut state);
        assert_eq!(state.common.args.output.as_os_str(), OsStr::from_bytes(b"first.\xff.dll"));
        assert_eq!(state.pe.out_implib.unwrap().as_os_str(), OsStr::from_bytes(b"first.\xff.lib"));
    }

    #[test]
    fn output_and_import_library_follow_lld_link() {
        let mut state = ParseState::default();
        state.input.push_file("dir/first.o.obj");
        state.input.push_file("second.obj");
        state.common.mode.set_platform_shared::<true>();
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new("first.o.dll"));
        assert_eq!(state.pe.out_implib.as_deref(), Some(Path::new("first.o.lib")));

        // A `/DEF` file is no first input, even one with no name to give.
        let mut state = ParseState::default();
        state.input.push_file("missing-definition.def");
        state.pe.definitions.push("missing-definition.def".into());
        state.input.push_file("sub/g.obj");
        state.common.mode.set_platform_shared::<true>();
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new("g.dll"));

        let mut state = ParseState::default();
        state.input.push_file("dir/kernel.obj");
        state.pe.driver = true;
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new("kernel.sys"));

        let mut state = ParseState::default();
        state.input.push_file("main.obj");
        state.common.args.output = "named.exe".into();
        state.common.args.output_explicit = true;
        apply(&mut state);
        assert_eq!(state.common.args.output, Path::new("named.exe"));
        assert_eq!(state.pe.out_implib, None, "an EXE gets no import library by default");

        let mut state = ParseState::default();
        state.input.push_file("lib.obj");
        state.common.mode.set_platform_shared::<true>();
        state.pe.no_implib = true;
        apply(&mut state);
        assert_eq!(state.pe.out_implib, None);
    }
}
