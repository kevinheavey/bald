use anyhow::{Result, bail};
use bald_args_state::ParseState;
use bald_driver_options::Driver;

/// An option word with non-UTF-8 bytes: joined `-L` takes them as a
/// directory, as GNU ld and ld.lld do; no other option can.
#[cold]
pub fn option(driver: Driver, source: &str, state: &mut ParseState<'_>) -> Result<()> {
    let word = state.input.native_argv.operand(source).map_err(anyhow::Error::msg)?.unwrap_or_default();
    use bald_native_argv::NativeOption;
    let bytes = word.as_os_str().as_encoded_bytes();
    match bald_native_argv::classify_option(bytes, driver == Driver::Macho, || {
        bald_driver_options::validate(driver, &word.to_string_lossy()).is_some()
    }) {
        NativeOption::LibraryDirectory(dir) => {
            #[cfg(unix)]
            let dir = std::path::PathBuf::from(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(dir));
            #[cfg(not(unix))]
            let dir = std::path::PathBuf::from(String::from_utf8_lossy(dir).into_owned());
            state.input.lib_dirs.push(dir);
            Ok(())
        }
        NativeOption::UnsupportedValue => {
            bail!("{}: non-UTF-8 values are not supported for this option", bald_input_file_name::of_path(&word))
        }
        NativeOption::Unknown => bail!("unknown argument: {}", bald_input_file_name::of_path(&word)),
    }
}
