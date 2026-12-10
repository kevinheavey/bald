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
