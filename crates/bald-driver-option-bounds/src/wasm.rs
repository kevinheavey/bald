//! Candidate positions and operand boundaries for WebAssembly driver selection.
fn next(args: &[&str], at: usize) -> Option<usize> {
    let arg = *args.get(at)?;
    if arg == "--" {
        return None;
    }
    let arity = usize::from(bald_args_spelling::wasm::separate_value(arg));
    Some(super::value_range(at, args.len(), arity).end)
}

/// Stop at the first WebAssembly group boundary at or beyond the
/// candidate, or at EOF if a visible separator ends the scan.
pub fn seek(args: &[&str], mut at: usize, target: usize) -> (bool, usize) {
    while at < target {
        let Some(end) = next(args, at) else { return (false, args.len()) };
        at = end;
    }
    (at == target, at)
}

/// Accept a joined selector or a head and its first operand.
pub fn marker(arg: &str, value: Option<&str>) -> bool {
    matches!(arg, "-mwasm32" | "-mwasm64")
        || matches!((arg, value), ("-m", Some("wasm32" | "wasm64")) | ("--flavor" | "-flavor", Some("wasm")))
}

fn candidate(args: &[&str], at: usize) -> bool {
    marker(args[at], args.get(at + 1).copied())
}

/// Skip driver selection entirely if no raw spelling is present.
pub fn possible(args: &[&str]) -> bool {
    let mut at = 0;
    while at < args.len() {
        if candidate(args, at) {
            return true;
        }
        at += 1;
    }
    false
}
