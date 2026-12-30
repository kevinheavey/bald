//! `--reproduce` for a command line the parser refuses: a wrong option or
//! script is one of the things a reproduction is wanted for.
use crate::{CommandLine, replay_command};
use bald_args_diagnostics::Diagnostics;
use bald_driver_options::Driver;
use bald_output_io::OutputTransaction;
use std::path::Path;

/// Write the archive ld.lld's command line asks for, if it does. It holds the
/// files the command line names: a refused one searches for no library.
#[cold]
pub fn reproduce(par: &bald_par::Par, diagnostics: &Diagnostics, command: CommandLine<'_, '_>) {
    if !command.program.is_some_and(bald_args_spelling::names_ld_lld) {
        return;
    }
    let driver = Driver::Elf;
    let unparsed = bald_reproduce::unparsed(command.argv, driver);
    let environment = bald_env::get(bald_env::Var::LldReproduce);
    let Some(archive) = unparsed.archive.map(std::ffi::OsStr::new).or(environment.as_deref()) else { return };
    let (archive, output) = (Path::new(archive), Path::new(unparsed.output.unwrap_or("a.out")));
    // Nothing has checked the paths against each other yet.
    let taken = unparsed.files.iter().map(|file| file.as_path()).chain([output]);
    if archive.as_os_str().is_empty() || { taken }.any(|path| bald_special_output::same_destination(archive, path)) {
        return;
    }
    let transaction = OutputTransaction::default();
    let response = bald_reproduce::replay_response(command.argv, None, false);
    let written = bald_reproduce::write(
        par,
        archive,
        output,
        &unparsed.files,
        [],
        command.argv,
        bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION")),
        &replay_command(command.program, command.frontend, response),
        &transaction,
        None,
        true,
        bald_reproduce::ResponseSyntax::Linker { driver, coff_output: false },
        &[],
        &[],
        |file, error| diagnostics.warn(format_args!("--reproduce: cannot read {}: {error}", file.display())),
    );
    if let Err(error) = written.and_then(|()| transaction.commit(par).map(drop).map_err(|failure| failure.error)) {
        diagnostics.warn(format_args!("cannot write --reproduce {}: {error:#}", archive.display()));
    }
}
