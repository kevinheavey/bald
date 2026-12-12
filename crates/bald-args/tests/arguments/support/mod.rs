pub mod accepted;
pub mod checked;
pub mod parsed;

pub fn driver<'a>(
    program: &str,
    argv: impl IntoIterator<Item = &'a str> + Send,
) -> bald_error_core::Result<bald_args::ParseOutcome<'a>> {
    bald_test_support_par::par(|par| {
        bald_args::parse_with_diagnostics_and_program(
            par,
            &bald_args_diagnostics::Diagnostics::default(),
            argv.into_iter(),
            Some(std::ffi::OsStr::new(program)),
        )
    })
}
