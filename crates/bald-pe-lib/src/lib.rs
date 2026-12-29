//! Embedded PE/COFF linking.
//!
//! [`link`] runs one link with a command line, as the `bald-pe` executable
//! would. The arguments exclude the program name and must have response files
//! already expanded. They are OS strings, so paths need not be UTF-8.
//! [`LinkOptions`] sets the program name, a thread limit, and whether the link
//! runs in a separate process.
//!
//! Warnings and reports go to stderr, as on the command line. Calls may run at
//! the same time if their outputs differ.
//!
//! # LTO
//!
//! The default `lto` feature builds Bald's LLVM LTO helper when this crate is
//! built. That needs an LLVM development SDK and a C++17 compiler, found
//! through `LLVM_CONFIG` or `llvm-config` on `PATH`; links that use LTO then
//! load that SDK's `libLTO` at run time. See the
//! [LTO requirements](https://github.com/kevinheavey/bald/blob/main/clanker-docs/LTO.md).
//! With `default-features = false`, no LLVM is needed and LLVM bitcode
//! inputs are unavailable. MSVC `/GL` support is independent of this feature.
//!
//! On x64 and ARM64 Windows, place a matching `bald-pe.exe` beside the host application
//! for automatic MSVC `/GL` links. The library runs the compiler there so its
//! handles and memory are released after every link. Applications that use
//! [`LinkOptions::with_isolated_linker`] already provide the executable.
//! A verified selection and object can skip the worker on warm links.
//! Native COFF links require no worker.
#![expect(clippy::pub_use, reason = "re-export the types `link` names so users need only this crate")]

use bald_env::isolated::Target;

#[doc(inline)]
pub use bald_error_core::{Error, ErrorKind, Result};
#[doc(inline)]
pub use bald_link_api::LinkOptions;

pub fn link<I, S>(argv: I, options: &LinkOptions) -> Result<()>
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    bald_link_isolate::run_native_args(argv, options, Target::Coff, "bald-pe", |argv, program| {
        bald_native_types::link_embedded(argv, program, options.max_threads(), bald_pe_frontend::link)
    })
}
