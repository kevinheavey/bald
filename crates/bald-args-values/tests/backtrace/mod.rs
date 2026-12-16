// These parser proofs must fail if they try to display a backtrace.
// Keep the symbol resolver out of the verifier input.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}
