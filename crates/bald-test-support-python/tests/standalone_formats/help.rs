use super::{Binaries, NAMES, fail, ok, run};

const ALWAYS: &str = "--color-diagnostics=always";
const NEVER: &str = "--color-diagnostics=never";
const NO_COLOR: &str = "--no-color-diagnostics";

fn startup(binaries: &Binaries, name: &str) {
    let summary = ok(binaries.linker(name).arg("--help"));
    let detailed = ok(binaries.linker(name).arg("--help-all"));
    let version = ok(binaries.linker(name).arg("--version"));
    assert!(summary.starts_with(&format!("{name} ")), "{summary}");
    if matches!(name, "bald" | "bald-elf") {
        assert!(summary.contains("--flavor NAME") && detailed.contains("--flavor NAME"));
        assert!(version.starts_with("bald LLD ") && version.contains("(compatible with GNU linkers)"), "{version}");
    }
    if name == "bald-wasm" {
        assert_eq!(detailed, summary);
        assert!(version.starts_with("bald LLD ") && !version.contains("compatible with GNU linkers"), "{version}");
    } else {
        let error = fail(&mut binaries.linker(name));
        assert!(error.starts_with(&format!("{name}: error[")) && error.contains("no input files"), "{error}");
    }
    if matches!(name, "bald-macho" | "bald-pe") {
        let option = if name == "bald-macho" { "-platform_version" } else { "/machine:" };
        assert!(summary.contains(option) && detailed.contains(option) && !detailed.contains("elf64-x86-64"));
        assert!(version.starts_with(&format!("{name} ")), "{version}");
        let output = run(binaries.linker(name).arg("--verbose"), false);
        assert!(!output.stdout.contains("OUTPUT_FORMAT"));
        assert!(output.stderr.contains("no input files"), "{}", output.stderr);
    }
    if name == "bald-macho" {
        let error = fail(binaries.linker(name).arg("--print-output-format"));
        assert!(error.contains("only available for ELF and PE/COFF"), "{error}");
    }
    if name == "bald-pe" {
        assert_eq!(ok(binaries.linker(name).arg("--print-output-format")), "pei-x86-64\n");
        for (machine, format) in [("x64", "x86-64"), ("x86", "i386"), ("arm64", "aarch64-little")] {
            let machine = format!("/machine:{machine}");
            for (flags, prefix) in [(&[][..], "pei-"), (&["-r"][..], "pe-")] {
                let output = ok(binaries.linker(name).arg(&machine).args(flags).arg("--print-output-format"));
                assert_eq!(output, format!("{prefix}{format}\n"));
            }
        }
    }
    for (variable, value) in
        [("BALD_INCREMENTAL", "bad"), ("BALD_THREADS", "bad"), ("BALD_CACHE", ""), ("BALD_LTO_ADAPTER", "")]
    {
        let output = run(binaries.linker(name).env(variable, value).arg("--help"), false);
        assert_eq!(output.status.code(), Some(1), "{}", output.stderr);
        assert!(output.stderr.contains(variable) && !output.stderr.contains("panicked"), "{}", output.stderr);
        assert!(output.stderr.starts_with(&format!("{name}: error[")), "{}", output.stderr);
    }
}

fn color(binaries: &Binaries, name: &str) {
    for (flags, colored) in [
        (&[ALWAYS][..], true),
        (&["--color-diagnostics=auto"][..], false),
        (&[NEVER][..], false),
        (&[ALWAYS, NO_COLOR][..], false),
        (&[NO_COLOR, ALWAYS][..], true),
    ] {
        let error = fail(binaries.linker(name).args(flags).arg("--obviously-invalid"));
        assert_eq!(error.contains("\x1b["), colored, "{error}");
        assert_eq!(error.matches("error[").count(), 1, "{error}");
    }
    for (flags, colored) in
        [(&["-o", ALWAYS][..], false), (&[ALWAYS, "-o", NEVER][..], true), (&["-o", "--", ALWAYS][..], true)]
    {
        let error = fail(binaries.linker(name).args(flags).arg("--obviously-invalid"));
        assert_eq!(error.contains("\x1b["), colored, "{error}");
    }
}

pub(super) fn check(binaries: &Binaries) {
    for name in NAMES {
        startup(binaries, name);
        color(binaries, name);
    }
    for (name, allowed) in [
        ("bald-elf", &["gnu", "ld.bfd", "ld.lld"][..]),
        ("bald-macho", &["darwin", "ld64.lld"][..]),
        ("bald-pe", &["link", "lld-link", "gnu", "ld.bfd", "ld.lld"][..]),
        ("bald-wasm", &["wasm", "wasm-ld"][..]),
    ] {
        for flag in ["--flavor", "-flavor"] {
            for flavor in ["ld.bfd", "ld.lld", "ld64.lld", "lld-link", "wasm-ld", "gnu", "darwin", "link", "wasm"] {
                let output = run(binaries.linker(name).args([flag, flavor, "--help"]), allowed.contains(&flavor));
                if !allowed.contains(&flavor) {
                    assert!(output.stderr.contains(&format!("cannot use {flag}")), "{}", output.stderr);
                }
            }
        }
    }
    for flavor in ["ld.bfd", "ld.lld", "ld64.lld", "lld-link", "wasm-ld"] {
        for (first, second) in [("--flavor", "-flavor"), ("-flavor", "--flavor")] {
            let error = fail(binaries.linker("bald").args([first, flavor, second, "ld.bfd"]));
            assert!(error.contains(second), "{error}");
        }
        let error = fail(binaries.linker("bald").args(["-flavor", flavor, "--personality=gnu"]));
        assert!(error.contains("--personality=gnu") || error.contains("--personality was removed"), "{error}");
    }
    for (flavor, option) in [("darwin", "-platform_version"), ("link", "/machine:"), ("wasm", "--no-entry")] {
        let version = ok(binaries.linker("bald").args(["--flavor", flavor, "--version"]));
        assert!(version.contains("LLD") && !version.contains("compatible with GNU linkers"), "{version}");
        let error = fail(binaries.linker("bald").args(["-flavor", flavor, ALWAYS, "--obviously-invalid"]));
        // As LLD prints it: build tools look for `error:`, without a category.
        assert_eq!(error.matches("\x1b[1;31merror:").count(), 1, "{error}");
        assert!(!error.contains("error["), "{error}");
        for request in ["--help", "--help-all"] {
            let help = ok(binaries.linker("bald").args(["--flavor", flavor, request]));
            assert!(help.contains(option) && !help.contains("elf64-x86-64"), "{help}");
        }
    }
    for name in ["bald", "bald-pe"] {
        for flags in [&["-m", "i386pep"][..], &["-flavor", "gnu", "-m", "i386pep"][..]] {
            for request in ["--help", "--help-all"] {
                let help = ok(binaries.linker(name).args(flags).arg(request));
                assert!(help.contains("GNU-style PE/COFF") && help.contains("--out-implib="), "{help}");
                assert!(!help.contains("elf64-x86-64") && !help.contains("/machine:"), "{help}");
            }
        }
    }
}
