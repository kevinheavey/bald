//! Resolve GNU long options and joined short operands in wasm-ld precedence order.
fn option_key(key: &str) -> &str {
    const GNU: &[&str] = &[
        "--Bsymbolic",
        "--Bdynamic",
        "--Bstatic",
        "--allow-multiple-definition",
        "--no-allow-multiple-definition",
        "--build-id",
        "--color-diagnostics",
        "--no-color-diagnostics",
        "--compress-relocations",
        "--demangle",
        "--no-demangle",
        "--emit-relocs",
        "--error-unresolved-symbols",
        "--export-dynamic",
        "--no-export-dynamic",
        "--end-lib",
        "--entry",
        "--fatal-warnings",
        "--no-fatal-warnings",
        "--gc-sections",
        "--no-gc-sections",
        "--help",
        "--mllvm",
        "--Map",
        "--noinhibit-exec",
        "--pie",
        "--no-pie",
        "--print-gc-sections",
        "--no-print-gc-sections",
        "--print-map",
        "--relocatable",
        "--rpath",
        "--rsp-quoting",
        "--shared",
        "--stack-first",
        "--no-stack-first",
        "--start-lib",
        "--strip-all",
        "--strip-debug",
        "--threads",
        "--trace",
        "--trace-symbol",
        "--undefined",
        "--unresolved-symbols",
        "--verbose",
        "--version",
        "--warn-unresolved-symbols",
        "--wrap",
        "--allow-undefined",
        "--import-undefined",
        "--allow-undefined-file",
        "--export",
        "--export-if-defined",
        "--keep-section",
        "--soname",
        "--whole-archive",
        "--no-whole-archive",
        "--features",
        "--extra-features",
        "--call_shared",
        "--dy",
        "--dn",
        "--non_shared",
        "--static",
        "--disable-verify",
        "--save-temps",
    ];
    match key {
        "-E" => "--export-dynamic",
        "-V" => "-v",
        "--library" | "-library" => "-l",
        "--library-path" | "-library-path" => "-L",
        // The table below matches only single-dash aliases of GNU long options.
        _ if key.len() <= 2 || !key.starts_with('-') || key.starts_with("--") => key,
        _ => GNU.iter().copied().find(|name| &name[1..] == key).unwrap_or(key),
    }
}

pub(super) fn split(arg: &str) -> Option<(&str, Option<&str>)> {
    // A joined short option keeps an `=` in its value: `-o=out` names `=out`,
    // and `-z=stack-size=1` is the unknown keyword `=stack-size=1`.
    let (key, inline) = match arg.as_bytes() {
        [b'-', b'o' | b'e' | b'u' | b'l' | b'L' | b'y' | b'z', b'=', ..] => (&arg[..2], Some(&arg[2..])),
        _ => arg.split_once('=').map_or((arg, None), |(k, v)| (k, Some(v))),
    };
    let key = option_key(key);
    let (key, inline) = match key.as_bytes() {
        [b'-', b'o' | b'O' | b'e' | b'z' | b'm' | b'L' | b'l' | b'u' | b'y', _, ..] => (&key[..2], Some(&arg[2..])),
        _ => (key, inline),
    };
    match inline {
        None => Some((key, None)),
        Some(value) => with_value(arg, key, value).map(|(key, name)| (key, Some(name))),
    }
}

// Only spellings with the same byte length can match.
fn flag_only(key: &str) -> bool {
    match key.len() {
        2 => ["-M", "-S", "-h", "-r", "-s", "-t", "-v"].contains(&key),
        3 => ["-dn", "-dy"].contains(&key),
        4 => ["--dn", "--dy", "-pie"].contains(&key),
        5 => ["--pie", "-fork", "-perf"].contains(&key),
        6 => ["--fork", "--help", "--perf", "--time", "-repro"].contains(&key),
        7 => ["--repro", "--stats", "--trace", "-shared", "-static"].contains(&key),
        8 => ["--no-pie", "--shared", "--static", "-Bstatic", "-no-fork"].contains(&key),
        9 => ["--Bstatic", "--end-lib", "--no-fork", "--verbose", "--version", "-Bdynamic"].contains(&key),
        10 => ["--Bdynamic", "--demangle", "--help-all", "--no-entry", "-Bsymbolic"].contains(&key),
        11 => ["--Bsymbolic", "--print-map", "--start-lib", "--strip-all", "-non_shared"].contains(&key),
        12 => ["--export-all", "--no-threads", "--non_shared", "--save-temps", "-call_shared"].contains(&key),
        13 => [
            "--call_shared",
            "--emit-relocs",
            "--gc-sections",
            "--help-hidden",
            "--incremental",
            "--no-demangle",
            "--no-warnings",
            "--relocatable",
            "--stack-first",
            "--strip-debug",
        ]
        .contains(&key),
        14 => ["--export-table", "--import-table"].contains(&key),
        15 => ["--shared-memory", "--whole-archive"].contains(&key),
        16 => [
            "--check-features",
            "--disable-verify",
            "--export-dynamic",
            "--fatal-warnings",
            "--growable-table",
            "--no-gc-sections",
            "--no-incremental",
            "--no-stack-first",
            "--noinhibit-exec",
        ]
        .contains(&key),
        17 => ["--allow-undefined"].contains(&key),
        18 => ["--experimental-pic", "--import-undefined", "--no-export-memory", "--no-whole-archive"].contains(&key),
        19 => [
            "--no-check-features",
            "--no-export-dynamic",
            "--no-fatal-warnings",
            "--no-shlib-sigcheck",
            "--print-gc-sections",
        ]
        .contains(&key),
        20 => ["--no-growable-memory"].contains(&key),
        21 => ["--merge-data-segments"].contains(&key),
        22 => ["--compress-relocations", "--no-color-diagnostics", "--no-print-gc-sections"].contains(&key),
        23 => ["--cooperative-threading"].contains(&key),
        24 => ["--lto-debug-pass-manager", "--no-merge-data-segments"].contains(&key),
        25 => ["--warn-unresolved-symbols"].contains(&key),
        26 => ["--error-unresolved-symbols", "--thinlto-emit-index-files"].contains(&key),
        27 => ["--allow-multiple-definition"].contains(&key),
        28 => ["--thinlto-emit-imports-files"].contains(&key),
        30 => ["--no-allow-multiple-definition"].contains(&key),
        _ => false,
    }
}

fn with_value<'a>(arg: &'a str, key: &'a str, value: &'a str) -> Option<(&'a str, &'a str)> {
    if flag_only(key) {
        // A flag-only long spelling cannot consume '=...'. With one dash,
        // wasm-ld can still match the joined -e and takes its entire suffix.
        return arg.strip_prefix("-e").map(|name| ("-e", name));
    }
    Some((key, value))
}

#[cfg(test)]
mod tests {
    use super::{flag_only, split, with_value};

    #[test]
    fn joined_entry_borrows_the_original_operand() {
        for (key, flag) in [
            ("--emit-relocs", true),
            ("--end-lib", true),
            ("--error-unresolved-symbols", true),
            ("--export-dynamic", true),
            ("--entry", false),
            ("--export", false),
        ] {
            assert_eq!(flag_only(key), flag);
            for text in ["", "=", "a=bλ", "💚\0=e"] {
                let full = format!("{key}={text}");
                let value = &full[key.len() + 1..];
                for single in [false, true] {
                    let token = &full[usize::from(single)..];
                    let direct = with_value(token, key, value);
                    let parsed = split(token);
                    if flag && !single {
                        assert_eq!(direct, None);
                        assert_eq!(parsed, None);
                        continue;
                    }
                    let (expected_key, operand) = if flag { ("-e", &token[2..]) } else { (key, value) };
                    let (option, actual) = direct.unwrap();
                    assert_eq!(option, expected_key);
                    assert!(std::ptr::eq(actual, operand));
                    assert_eq!(parsed, Some((expected_key, Some(operand))));
                    assert!(std::ptr::eq(parsed.unwrap().1.unwrap(), operand));
                }
            }
        }
    }
}
