// Kani otherwise includes the symbol resolver in each parser proof.
// Formatting a backtrace must fail these checks even on error paths.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}
