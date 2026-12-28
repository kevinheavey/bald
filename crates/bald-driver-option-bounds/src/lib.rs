//! Operand boundaries for the driver options' word scanner, and link.exe's options that lld-link lacks.
pub mod wasm;

// The next group starts at a known word boundary. Limit the range before
// adding its length, including when the final option is missing operands.
pub fn value_range(head: usize, end: usize, arity: usize) -> std::ops::Range<usize> {
    let start = head + 1;
    start..start + arity.min(end - start)
}

/// If this returns false, the cursor can restart at `cut`: even treating
/// every preceding word as a potential head, no owner could cover the cut.
pub fn may_be_owned(floor: usize, cut: usize, maximum: usize, arity: impl Fn(usize) -> usize) -> bool {
    (1..=maximum.min(cut - floor)).any(|distance| arity(cut - distance) >= distance)
}

/// link.exe options lld-link lacks, which the PE parser ignores: `/CLR...` and
/// others, for CLR images only (LLD #35687), and `/WINMD:NO` (LLD #58445).
pub fn link_exe_option(arg: &str) -> bool {
    let [0..=127, ..] = arg.as_bytes() else { return false };
    let option = arg.split_at(1).1;
    let (name, value) = option.split_once(':').unwrap_or((option, ""));
    name.eq_ignore_ascii_case("clrthreadattribute")
        || name.eq_ignore_ascii_case("clrimagetype")
        || name.eq_ignore_ascii_case("clrsupportlasterror")
        || name.eq_ignore_ascii_case("clrunmanagedcodecheck")
        || name.eq_ignore_ascii_case("noassembly")
        || name.eq_ignore_ascii_case("assemblyresource")
        || name.eq_ignore_ascii_case("assemblylinkresource")
        || name.eq_ignore_ascii_case("assemblymodule")
        || name.eq_ignore_ascii_case("keyfile")
        || name.eq_ignore_ascii_case("keycontainer")
        || name.eq_ignore_ascii_case("genprofile")
        || name.eq_ignore_ascii_case("fastgenprofile")
        || name.eq_ignore_ascii_case("useprofile")
        || name.eq_ignore_ascii_case("pgd")
        || name.eq_ignore_ascii_case("winmd") && value.eq_ignore_ascii_case("no")
}
