#![cfg(all(kani, unix))]

use anyhow::{Result, bail};
use bald_args_common::{Input, InputKind};
use bald_args_macho::MachoArgs;
use bald_args_state::{CommonState, InputState};
use bald_args_values::check_input_format;
use std::path::PathBuf;

use bald_args_spelling::JoinedValues;
use bald_args_state::{ElfDynamicState, ElfLinkState, ParseAction};
use std::mem::ManuallyDrop;
use std::os::unix::ffi::OsStrExt;

mod driver {
    include!("../src/driver.rs");
}

pub mod valid_driver {
    // These handlers only receive valid options. Any diagnostic or file-list read is a proof failure.
    pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
        panic!("unexpected diagnostic for a valid option")
    }

    pub fn unexpected_filelist(_: &str, _: impl FnMut(bald_args_macho::FilelistPath)) -> std::io::Result<()> {
        panic!("unexpected file-list read")
    }

    pub fn unexpected_error_drop(_: &mut anyhow::Error) {
        panic!("unexpected parser error")
    }

    pub fn unexpected_error<M>(_: M) -> anyhow::Error {
        panic!("unexpected error construction")
    }
}

#[kani::proof]
#[kani::stub(anyhow::Error::msg, valid_driver::unexpected_error)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, valid_driver::unexpected_error_drop)]
#[kani::stub(bald_args_macho::for_filelist, valid_driver::unexpected_filelist)]
#[kani::stub(std::fmt::format, valid_driver::unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(36)]
fn force_load_consumes_one_path_and_preserves_neighboring_archive_modes() {
    if kani::any() {
        check_operand::<true>();
    } else {
        check_operand::<false>();
    }
}

fn check_operand<const NATIVE: bool>() {
    const ENCODED: &str = "--bald-internal-native-file=61ff";
    let operand = if NATIVE { ENCODED } else { "-all_load" };
    let mut words = vec![bald_native_argv::HEADER, operand, "next"];
    let mut input = ManuallyDrop::new(InputState::default());
    let mut macho = ManuallyDrop::new(MachoArgs::default());
    let mut common = ManuallyDrop::new(CommonState::default());
    input.native_argv = bald_native_argv::Parse::prepare(&mut words);
    let named: bool = kani::any();
    macho.ld64_syntax = named;
    common.cross_driver_options = !named;
    let global: bool = kani::any();
    macho.all_load = global;
    let before: bool = kani::any();
    let after: bool = kani::any();
    input.inputs = Vec::with_capacity(3);
    input.whole_archive = before;
    input.push_file("before");
    input.whole_archive = after;
    let mut rest = words.into_iter();
    let mut args = JoinedValues::new(&mut rest, named);
    let action = ManuallyDrop::new(driver::handle(
        "-force_load",
        &mut args,
        driver::State {
            input: &mut input,
            formats: &mut Vec::new(),
            common: &mut common,
            macho: &mut macho,
            elf_link: &mut ManuallyDrop::new(ElfLinkState::default()),
            elf_dynamic: &mut ManuallyDrop::new(ElfDynamicState::default()),
        },
    ));
    assert!(matches!(&*action, Ok(ParseAction::Handled)));
    assert!(args.next() == Some("next") && args.next().is_none());
    assert!(input.native_argv.finish().is_ok());
    input.push_file("after");
    let [earlier, forced, later] = input.inputs.as_slice() else { panic!("wrong input count") };
    assert!(matches!(&earlier.kind, InputKind::File(text) if text.as_ref() == "before"));
    assert!(matches!(&later.kind, InputKind::File(text) if text.as_ref() == "after"));
    assert_eq!(earlier.whole_archive, before);
    assert_eq!(later.whole_archive, after);
    assert_eq!(macho.all_load, global);
    assert!(forced.whole_archive && !forced.direct && earlier.direct && later.direct);
    if NATIVE {
        assert!(matches!(&forced.kind, InputKind::NativeFile(path) if path.as_os_str().as_bytes() == b"a\xff"));
    } else {
        assert!(matches!(&forced.kind, InputKind::File(path) if path.as_ref() == "-all_load"));
    }
    // One witness for each specialized operand, under independent scope flags.
    kani::cover!(if NATIVE { !before && !after } else { named && global });
}
