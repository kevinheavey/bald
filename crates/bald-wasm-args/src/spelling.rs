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

fn with_value<'a>(arg: &'a str, key: &'a str, value: &'a str) -> Option<(&'a str, &'a str)> {
    if matches!(
        key,
        "--verbose"
            | "--print-map"
            | "-M"
            | "--trace"
            | "-t"
            | "--time"
            | "--stats"
            | "--perf"
            | "-perf"
            | "--repro"
            | "-repro"
            | "--fork"
            | "-fork"
            | "--no-fork"
            | "-no-fork"
            | "--incremental"
            | "--no-incremental"
            | "--no-threads"
            | "--print-gc-sections"
            | "--no-print-gc-sections"
            | "-r"
            | "--relocatable"
            | "--shared"
            | "-shared"
            | "--pie"
            | "-pie"
            | "--no-pie"
            | "--Bsymbolic"
            | "-Bsymbolic"
            | "--demangle"
            | "--no-demangle"
            | "--Bstatic"
            | "-Bstatic"
            | "--static"
            | "-static"
            | "--non_shared"
            | "-non_shared"
            | "--dn"
            | "-dn"
            | "--Bdynamic"
            | "-Bdynamic"
            | "--call_shared"
            | "-call_shared"
            | "--dy"
            | "-dy"
            | "--experimental-pic"
            | "--check-features"
            | "--no-check-features"
            | "--merge-data-segments"
            | "--no-merge-data-segments"
            | "--shared-memory"
            | "--cooperative-threading"
            | "--compress-relocations"
            | "--no-growable-memory"
            | "--emit-relocs"
            | "--noinhibit-exec"
            | "--allow-multiple-definition"
            | "--no-allow-multiple-definition"
            | "--save-temps"
            | "--thinlto-emit-index-files"
            | "--thinlto-emit-imports-files"
            | "--lto-debug-pass-manager"
            | "--disable-verify"
            | "--stack-first"
            | "--no-stack-first"
            | "--help"
            | "--help-all"
            | "--help-hidden"
            | "-h"
            | "--version"
            | "-v"
            | "--export-dynamic"
            | "--no-export-dynamic"
            | "--fatal-warnings"
            | "--no-fatal-warnings"
            | "--no-shlib-sigcheck"
            | "--no-color-diagnostics"
            | "--warn-unresolved-symbols"
            | "--error-unresolved-symbols"
            | "--no-warnings"
            | "--no-export-memory"
            | "--import-table"
            | "--export-table"
            | "--growable-table"
            | "--no-entry"
            | "--export-all"
            | "--allow-undefined"
            | "--import-undefined"
            | "--gc-sections"
            | "--no-gc-sections"
            | "--start-lib"
            | "--end-lib"
            | "--whole-archive"
            | "--no-whole-archive"
            | "--strip-all"
            | "-s"
            | "--strip-debug"
            | "-S"
    ) {
        // A flag-only long spelling cannot consume '=...'. With one dash,
        // wasm-ld can still match the joined -e and takes its entire suffix.
        return arg.strip_prefix("-e").map(|name| ("-e", name));
    }
    Some((key, value))
}

#[cfg(kani)]
mod proofs {
    use super::with_value;

    #[kani::proof]
    #[kani::unwind(32)]
    fn joined_entry_preserves_the_original_operand() {
        let choice = kani::any::<u8>() % 6;
        let (key, full) = match choice {
            0 => ("--emit-relocs", "--emit-relocs=a=bλ"),
            1 => ("--end-lib", "--end-lib=a=bλ"),
            2 => ("--error-unresolved-symbols", "--error-unresolved-symbols=a=bλ"),
            3 => ("--export-dynamic", "--export-dynamic=a=bλ"),
            4 => ("--entry", "--entry=a=bλ"),
            _ => ("--export", "--export=a=bλ"),
        };
        let single: bool = kani::any();
        let count = usize::from(kani::any::<u8>());
        kani::assume(count <= "a=bλ".len());
        let end = key.len() + 1 + count;
        let Some(token) = full.get(usize::from(single)..end) else { return };
        let value = &full[key.len() + 1..end];
        let actual = with_value(token, key, value);
        let expected = if choice >= 4 {
            Some((key, value))
        } else if single {
            Some(("-e", &token[2..]))
        } else {
            None
        };
        assert_eq!(actual.is_some(), expected.is_some());
        if let (Some((option, operand)), Some((expected_option, suffix))) = (actual, expected) {
            assert_eq!(option, expected_option);
            assert_eq!(operand.len(), suffix.len());
            assert_eq!(operand.as_ptr(), suffix.as_ptr());
        }
        kani::cover!(single && choice == 3 && count == "a=bλ".len());
    }
}
