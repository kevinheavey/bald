//! Embedded linking for ELF, Mach-O, PE/COFF and WebAssembly.
//!
//! [`link`] runs one link with typed inputs, output, and target settings.
//! [`link_to_memory`] returns the output instead of writing a file.
//! [`LinkOptions`] sets a thread limit and controls process isolation.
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
//! With `default-features = false`, no LLVM is needed, and a link that needs
//! LTO fails.
#![expect(clippy::pub_use, reason = "expose the public request and error types through the library crate")]
mod request;
mod request_types;

use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

#[doc(inline)]
pub use bald_error_core::{Error, ErrorKind, Result};
#[doc(inline)]
pub use request_types::{
    ElfOptions, ElfOutput, LinkInput, LinkRequest, LinkTarget, MachoArchitecture, MachoOptions, MachoOutput,
    MachoPlatform, MachoPlatformVersion, MemoryInput, PeEntry, PeOptions, PeOutput, PeSubsystem, WasmAddressWidth,
    WasmEntry, WasmOptions, WasmOutput,
};

/// Host controls for a typed link request. The request chooses the driver.
#[derive(Clone, Debug, Default)]
pub struct LinkOptions {
    host: bald_link_api::ProcessLinkOptions,
}

impl LinkOptions {
    /// Run this link in a universal or matching format-specific Bald executable
    /// that supports this library's isolated link requests.
    #[must_use]
    pub fn with_isolated_linker(mut self, path: impl Into<PathBuf>) -> Self {
        self.host = self.host.with_isolated_linker(path);
        self
    }

    pub fn isolated_linker(&self) -> Option<&Path> {
        self.host.isolated_linker()
    }

    /// Limit the worker count chosen for this link.
    #[must_use]
    pub fn with_max_threads(mut self, maximum: NonZeroUsize) -> Self {
        self.host = self.host.with_max_threads(maximum);
        self
    }

    pub fn max_threads(&self) -> Option<NonZeroUsize> {
        self.host.max_threads()
    }
}

/// Link using a typed request. The request selects the format and driver
/// conventions, and `options` supplies the thread limit and process isolation.
/// Use the universal `bald` or a matching format-specific Bald executable
/// for isolation.
///
/// For PE requests, the typed arguments take the place of the `LINK` and
/// `_LINK_` command-line defaults. Library search paths from `LIB` are
/// available in either mode.
///
/// Use UTF-8 paths for the output, library search directories, and archives
/// named by [`LinkInput::WholeArchive`] in Mach-O and PE requests. On Unix,
/// [`LinkInput::File`] accepts non-UTF-8 paths.
pub fn link(request: &LinkRequest, options: &LinkOptions) -> Result<()> {
    run(request, options, None)
}

/// Link as [`link`] does, but return the output instead of writing a file.
///
/// The inputs may be files, [`LinkInput::Memory`], or both. The request's
/// output path only names the image in diagnostics: nothing is created,
/// replaced or read there.
///
/// This is implemented for ELF executables and shared libraries, linked in
/// this process. Other requests fail with [`ErrorKind::UnsupportedFeature`].
///
/// ```no_run
/// use bald_lib::{ElfOptions, LinkInput, LinkOptions, LinkRequest, LinkTarget, MemoryInput};
///
/// # fn compile() -> Vec<u8> { Vec::new() }
/// let object: Vec<u8> = compile();
/// let request = LinkRequest::new(
///     "program",
///     LinkTarget::Elf(ElfOptions::default()),
///     [LinkInput::Memory(MemoryInput::new("main.o", object))],
/// );
/// let image = bald_lib::link_to_memory(&request, &LinkOptions::default())?;
/// assert!(image.starts_with(b"\x7fELF"));
/// # Ok::<(), bald_lib::Error>(())
/// ```
pub fn link_to_memory(request: &LinkRequest, options: &LinkOptions) -> Result<LinkedImage> {
    match &request.target {
        LinkTarget::Elf(elf) if elf.kind != ElfOutput::Relocatable => {}
        LinkTarget::Elf(_) => return Err(request::unsupported("relocatable output cannot be written to memory yet")),
        LinkTarget::Macho(_) | LinkTarget::Pe(_) | LinkTarget::Wasm(_) => {
            return Err(request::unsupported("only ELF output can be written to memory yet"));
        }
    }
    let output = std::sync::Arc::new(bald_link_memory::Output::default());
    run(request, options, Some(output.clone()))?;
    output.take().map(LinkedImage).ok_or_else(|| {
        bald_error::message(ErrorKind::InternalInvariant, "internal error: the link left no image in memory")
    })
}

/// The output of [`link_to_memory`]: the bytes that [`link`] would have
/// written to a file, starting at a page boundary.
pub struct LinkedImage(bald_link_memory::Image);

impl std::ops::Deref for LinkedImage {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl AsRef<[u8]> for LinkedImage {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl std::fmt::Debug for LinkedImage {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("LinkedImage").field("len", &self.len()).finish()
    }
}

fn run(
    request: &LinkRequest,
    options: &LinkOptions,
    output: Option<std::sync::Arc<bald_link_memory::Output>>,
) -> Result<()> {
    use bald_env::isolated::Target;
    let target = request::target(&request.target);
    let program = target.driver();
    let options = &options.host;
    let argv = request::arguments(request, target)?;
    let memory = bald_link_memory::Link { inputs: request::memory_inputs(request)?, output };
    let memory = (memory.output.is_some() || !memory.inputs.is_empty()).then_some(&memory);
    if memory.is_some() && target != Target::Elf {
        return Err(request::unsupported("only ELF links can take inputs from memory yet"));
    }
    if memory.is_some() && options.isolated_linker().is_some() {
        return Err(request::unsupported("an isolated linker cannot share this process's memory"));
    }
    if target == Target::Wasm && options.isolated_linker().is_none() {
        return bald_wasm_lib::link(&argv, options);
    }
    let argv = argv.iter().map(std::ffi::OsString::as_os_str).collect::<Vec<_>>();
    bald_link_isolate::run_typed(&argv, options, target, |argv| {
        let invocation = bald_native_types::Invocation::embedded()
            .with_program(Some(std::ffi::OsStr::new(program)))
            .with_target(Some(target))
            .with_memory(memory)
            .with_max_threads(options.max_threads());
        bald_native_dispatch::link(argv, invocation).map(|_| ()).map_err(|e| e.into_error())
    })
}
