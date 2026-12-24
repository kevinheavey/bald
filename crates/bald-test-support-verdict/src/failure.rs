//! How a linker run failed: whether it refused its inputs or broke.

use std::collections::BTreeSet;

/// How a linker run failed.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    /// It said why it does not link the program: its errors.
    Refused(BTreeSet<String>),
    /// It panicked, was killed by a signal or did not end, or failed without a
    /// word: a bug, whatever another link of the program does.
    Broke(String),
}

impl Failure {
    /// What a failing run's exit `code` (none after a signal) and `stderr` tell.
    pub fn of(code: Option<i32>, stderr: &str) -> Failure {
        // A compiler driver exits with 1 itself and says how the linker ended.
        let crash = ["panicked at", "terminated with signal", "ld returned 101 exit status", "internal compiler error"];
        if let Some(line) = stderr.lines().find(|line| crash.iter().any(|sign| line.contains(sign))) {
            return Failure::Broke(line.to_owned());
        }
        // 101 is a panic's code; Windows gives an exception's as the exit code.
        if !code.is_some_and(|code| (1..101).contains(&code)) {
            return Failure::Broke(format!("exit code {code:?}"));
        }
        let errors: BTreeSet<String> = (stderr.lines())
            .filter(|line| !line.starts_with("collect2: ") && !line.starts_with("clang: "))
            .filter_map(error)
            .collect();
        if errors.is_empty() { Failure::Broke("no error message".into()) } else { Failure::Refused(errors) }
    }
}

/// What an error line says: `bald: error: ...` or `bald: error[kind]: ...`.
fn error(line: &str) -> Option<String> {
    let (_, rest) = line.split_once("error")?;
    let rest = if rest.starts_with('[') { rest.split_once(']')?.1 } else { rest };
    rest.strip_prefix(": ").map(|error| error.trim().to_owned())
}

/// Whether an error is about several definitions of one of `names`, the only
/// fault edits give a program. (A function's companion goes by its name too.)
pub fn of_duplicate(error: &str, names: &[&str]) -> bool {
    let mut words = error.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
    ["duplicate symbol", "duplicate COMDAT", "multiple definition"].iter().any(|kind| error.contains(kind))
        && words.any(|word| names.iter().any(|name| word.ends_with(name)))
}

#[cfg(test)]
mod tests {
    use super::{Failure, of_duplicate};

    #[test]
    fn only_an_error_message_is_a_refusal() {
        let refusal =
            "bald:    pe-icf:    0.011 ms\nbald: error[symbol-resolution]: duplicate symbol `_f1` defined in a.o\n";
        let refused = |error: &str| Failure::Refused([error.to_owned()].into());
        assert_eq!(Failure::of(Some(1), refusal), refused("duplicate symbol `_f1` defined in a.o"));
        let driver = "ld.bfd: error: .data not found for insert\ncollect2: error: ld returned 1 exit status\n";
        assert_eq!(Failure::of(Some(1), driver), refused(".data not found for insert"));
        for (code, stderr) in [
            (None, ""),
            (Some(1), ""),
            (Some(101), refusal),
            (Some(-1073741819), refusal),
            (Some(1), "thread 'main' panicked at src/lib.rs:1:1:\ncollect2: error: ld returned 101 exit status\n"),
            (Some(1), "collect2: fatal error: ld terminated with signal 11 [Segmentation fault]\n"),
        ] {
            assert!(matches!(Failure::of(code, stderr), Failure::Broke(_)), "{code:?} {stderr}");
        }
    }

    #[test]
    fn a_duplicate_is_of_a_name_defined_twice() {
        let error = "duplicate symbol `_fuzz_f10` defined in a.o and b.o";
        assert!(of_duplicate(error, &["fuzz_f2", "fuzz_f10"]));
        assert!(of_duplicate("duplicate COMDAT `fuzz_f2` in a.obj and b.obj", &["fuzz_f2"]));
        assert!(!of_duplicate(error, &["fuzz_f1"]));
        assert!(!of_duplicate("undefined symbol `_fuzz_f10`", &["fuzz_f10"]));
    }
}
