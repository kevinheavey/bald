pub fn accepted(program: &str, options: &[&str]) -> bool {
    crate::support::driver(program, options.iter().copied().chain(["input.o"])).is_ok()
}
