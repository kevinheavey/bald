use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::Value;

use super::{Binaries, Inputs, bytes, fail, ok, remove, run, text};

const PREVIOUS: &[u8] = b"previous output";

fn detected_formats(binaries: &Binaries, inputs: &Inputs, root: &Path) {
    let mut probes = vec![
        (inputs.elf.object.clone(), "elf64-x86-64", "bald-elf"),
        (inputs.pe.object.clone(), "pei-x86-64", "bald-pe"),
    ];
    for (triple, expected, standalone) in [
        ("i686-unknown-linux-gnu", "elf32-i386", "bald-elf"),
        ("i686-pc-windows-msvc", "pei-i386", "bald-pe"),
        ("aarch64-pc-windows-msvc", "pei-aarch64-little", "bald-pe"),
    ] {
        let object = root.join(format!("{triple}.o"));
        ok(Command::new("clang")
            .arg(format!("--target={triple}"))
            .arg("-c")
            .arg(&inputs.source)
            .arg("-o")
            .arg(&object));
        probes.push((object, expected, standalone));
    }
    let output = root.join("probe-must-not-link");
    for (object, expected, standalone) in &probes {
        for name in ["bald", standalone] {
            let inferred = ok(binaries.linker(name).arg("--print-output-format").arg(object).arg("-o").arg(&output));
            assert_eq!(inferred, format!("{expected}\n"), "{name}: {object:?}");
            assert!(!output.exists());
        }
    }
    for (object, message) in [
        (&inputs.macho.object, "only available for ELF and PE/COFF"),
        (&inputs.wasm.object, "unsupported WebAssembly option"),
    ] {
        let error = fail(binaries.linker("bald").arg("--print-output-format").arg(object));
        assert!(error.contains(message), "{error}");
    }
    if Command::new("llvm-ar").arg("--version").output().is_ok() {
        let (object, expected, standalone) = probes.last().unwrap();
        let archive = root.join("arm64-pe.lib");
        ok(Command::new("llvm-ar").arg("rcs").arg(&archive).arg(object));
        for name in ["bald", standalone] {
            let inferred = ok(binaries.linker(name).arg("--print-output-format").arg(&archive));
            assert_eq!(inferred, format!("{expected}\n"));
        }
    }
}

/// Each executable reports its own package version (`bald` 1.1.0 ships
/// beside `bald-wasm` 1.0.2): compare the rest of the banner.
fn unversioned(text: &str) -> String {
    let Some((head, tail)) = text.split_once("(bald-") else { return text.to_owned() };
    tail.split_once(')').map_or_else(|| text.to_owned(), |(_, rest)| format!("{head}(bald-VERSION){rest}"))
}

fn wasm_information(binaries: &Binaries, object: &Path, root: &Path) {
    let output = root.join("information-must-not-link.wasm");
    for request in ["--help", "--version"] {
        let expected = unversioned(&ok(binaries.linker("bald-wasm").arg(request)));
        for flavor in [&[][..], &["--flavor", "wasm-ld"][..]] {
            for args in [
                &[request, "--no-entry", text(object)][..],
                &["--no-entry", text(object), request][..],
                &[request, text(object)][..],
                &[request, text(object), "--allow-undefined-file=missing-allowlist"][..],
            ] {
                let result = ok(binaries.linker("bald").args(flavor).args(args).arg("-o").arg(&output));
                assert_eq!(unversioned(&result), expected, "{args:?}");
                assert!(!output.exists());
            }
            let result = run(binaries.linker("bald").args(flavor).args([request, text(object), "--badflag"]), false);
            assert_eq!(unversioned(&result.stdout), expected);
            assert!(result.stderr.contains("--badflag"), "{}", result.stderr);
        }
    }
}

fn gnu_driver(binaries: &Binaries, object: &Path, root: &Path) {
    for flavor in ["ld.bfd", "ld.lld"] {
        let output = root.join(format!("{flavor}.exe"));
        let args = ["-e", "entry", "-o", text(&output), text(object)];
        let error = fail(binaries.linker("bald").args(["--flavor", flavor]).args(args).current_dir(root));
        assert!(error.contains("links Elf inputs; detected Coff"), "{error}");
        assert!(!output.exists());
        ok(binaries
            .linker("bald")
            .args(["--flavor", flavor, "-m", "i386pep", "--subsystem=console"])
            .args(args)
            .current_dir(root));
        assert!(bytes(&output).starts_with(b"MZ"));
        remove(&output);
        ok(binaries.linker("bald-pe").args(["--flavor", flavor, "--subsystem=console"]).args(args).current_dir(root));
        assert!(bytes(&output).starts_with(b"MZ"));
        let help = ok(binaries.linker("bald-pe").args(["--flavor", flavor, "--help"]));
        assert!(help.contains("GNU-style PE/COFF"), "{help}");
        let help = ok(binaries.linker("bald").args(["--flavor", flavor, "--help"]));
        assert!(help.contains("a fast ELF linker") && !help.contains("detected automatically"), "{help}");
    }
    assert_eq!(
        ok(binaries.linker("bald-pe").args(["--flavor", "ld.bfd", "--print-output-format"])).trim(),
        "pei-x86-64"
    );
    for (mode, expected) in [(&[][..], "pei-x86-64"), (&["-m", "elf_x86_64"][..], "elf64-x86-64")] {
        let selected = ok(binaries
            .linker("bald")
            .args(["--flavor", "ld.bfd"])
            .args(mode)
            .arg("--print-output-format")
            .env("LDEMULATION", "i386pep"));
        assert_eq!(selected.trim(), expected);
    }
    for name in ["bald", "bald-pe"] {
        let output = root.join(format!("{name}-mingw-output"));
        ok(binaries
            .linker(name)
            .args(["-flavor", "gnu", "-m", "i386pep", "-e", "entry"])
            .arg(object)
            .arg("-o")
            .arg(&output));
        for program in ["x86_64-w64-mingw32-ld", "ld"] {
            let directory = root.join(format!("{name}-{program}-driver"));
            fs::create_dir(&directory).unwrap();
            let alias = directory.join(format!("{program}{}", std::env::consts::EXE_SUFFIX));
            if fs::hard_link(binaries.path(name), &alias).is_err() {
                fs::copy(binaries.path(name), &alias).unwrap();
            }
            let command = || {
                let mut command = Command::new(&alias);
                command.args(["--no-fork", "--no-incremental"]);
                if program == "ld" {
                    command.args(["-m", "i386pep"]);
                }
                command.args([text(object), "-e", "entry", "-o", text(&output)]);
                command
            };
            ok(&mut command());
            let expected = bytes(&output);
            for value in ["-mwasm32", "-mi386pep", "--personality=invalid", "--chroot=missing"] {
                ok(command().args(["-output-def", value]).current_dir(root));
                assert_eq!(bytes(&output), expected, "{name}: {value}");
                assert!(root.join(value).is_file());
            }
            for option in ["-major-image-version", "-minor-image-version"] {
                let equals = format!("{option}=0");
                for args in [&[option, "0"][..], &[equals.as_str()][..]] {
                    ok(command().args(args).current_dir(root));
                    assert_eq!(bytes(&output), expected, "{name}: {args:?}");
                }
            }
        }
    }
}

fn compatible_operands(binaries: &Binaries, object: &Path, root: &Path) {
    for name in ["bald", "bald-elf"] {
        let output = root.join("literal-native-output");
        let command = || {
            let mut command = binaries.linker(name);
            command.args(["--no-fork", "--no-incremental", text(object), "-e", "entry", "-o", text(&output)]);
            command
        };
        ok(&mut command());
        let expected = bytes(&output);
        for option in ["--thread-count-initial", "--icf-iterations", "--time-trace-file"] {
            for value in ["--personality=invalid", "--chroot=missing", "-mwasm32", "-mi386pep", "-arch"] {
                ok(command().args([option, value]).current_dir(root));
                assert_eq!(bytes(&output), expected, "{name}: {option} {value}");
                if option == "--time-trace-file" {
                    let trace: Value = serde_json::from_slice(&bytes(&root.join(value))).unwrap();
                    assert!(trace["traceEvents"].as_array().is_some_and(|events| !events.is_empty()));
                }
            }
        }
        for args in [&["--threads=0x2", "--thread-count=2"][..], &["--threads=0x2", "--thread-count", "2"][..]] {
            ok(command().args(args));
            assert_eq!(bytes(&output), expected, "{name}: {args:?}");
        }
    }
    if cfg!(not(windows)) {
        let spaced = root.join("input with spaces.o");
        fs::copy(object, &spaced).unwrap();
        fs::write(root.join("posix-inputs.rsp"), "'input with spaces.o'\n").unwrap();
        for name in ["bald", "bald-elf"] {
            let output = "--rsp-quoting=windows";
            ok(binaries.linker(name).args(["-e", "entry", "-o", output, "@posix-inputs.rsp"]).current_dir(root));
            assert!(bytes(&root.join(output)).starts_with(b"\x7fELF"));
            remove(&root.join(output));
            let quoted = root.join(r"literal\object.o");
            let output = root.join("bfd-response.out");
            let rsp = root.join("bfd-response.rsp");
            fs::copy(object, &quoted).unwrap();
            ok(binaries.linker(name).args(["-flavor", "ld.bfd", "-e", "entry", text(&quoted), "-o", text(&output)]));
            let expected = bytes(&output);
            remove(&output);
            fs::write(&rsp, "-e entry 'literal\\object.o' -o 'bfd-response.out'\n").unwrap();
            ok(binaries.linker(name).args(["-flavor", "ld.bfd"]).arg(format!("@{}", rsp.display())).current_dir(root));
            assert_eq!(bytes(&output), expected, "{name}: GNU response quoting");
        }
    }
}

fn diagnostic_operands(binaries: &Binaries, inputs: &Inputs, root: &Path) {
    let always = "--color-diagnostics=always";
    let never = "--color-diagnostics=never";
    for (name, prefix, holders) in [
        ("bald-pe", &["-m", "i386pep"][..], &["--stack", "--output-def", "--file-alignment"][..]),
        ("bald", &["-m", "i386pep"][..], &["--stack", "--output-def", "--file-alignment"][..]),
        ("bald-wasm", &[][..], &["--export", "--thinlto-cache-dir", "--allow-undefined-file", "-mllvm"][..]),
        (
            "bald",
            &["-flavor", "wasm"][..],
            &["--export", "--thinlto-cache-dir", "--allow-undefined-file", "-mllvm"][..],
        ),
        (
            "bald",
            &[text(&inputs.wasm.object)][..],
            &["--export", "--thinlto-cache-dir", "--allow-undefined-file", "-mllvm"][..],
        ),
    ] {
        for holder in holders {
            for (leading, value, colored) in [(&[][..], always, false), (&[always][..], never, true)] {
                let error = fail(
                    binaries
                        .linker(name)
                        .args(prefix)
                        .args(leading)
                        .args([holder, &value, &"--obviously-invalid"])
                        .current_dir(root),
                );
                assert_eq!(error.contains("\x1b["), colored, "{name} {prefix:?} {holder}: {error}");
            }
        }
    }
    let output = root.join("warnings.dylib");
    for name in ["bald", "bald-macho"] {
        let command = || {
            let mut command = binaries.linker(name);
            command
                .args(["-arch", "x86_64", "-dylib", "--no-fork", "-platform_version", "macos", "11.0", "11.0"])
                .arg(&inputs.macho.object)
                .arg("-o")
                .arg(&output);
            command
        };
        ok(command().args(["-s", "-w"]));
        for flags in [["-s", "-w", "-fatal_warnings"], ["-fatal_warnings", "-w", "-s"]] {
            let error = fail(command().args(flags));
            assert!(error.contains("error: Option `-s' is obsolete") && !error.contains("warning:"), "{error}");
        }
    }
    let output = root.join("fatal-warning.wasm");
    for name in ["bald", "bald-wasm"] {
        for flags in [&[][..], &["--thinlto-index-only"][..]] {
            fs::write(&output, PREVIOUS).unwrap();
            let error = fail(
                binaries
                    .linker(name)
                    .arg("--no-entry")
                    .arg(&inputs.wasm.object)
                    .args(["--no-fork", "-z", "unknown-diagnostic-test", "--fatal-warnings"])
                    .args(flags)
                    .arg("-o")
                    .arg(&output),
            );
            assert_eq!(error, "bald: error: unknown -z value: unknown-diagnostic-test\n");
            assert_eq!(bytes(&output), PREVIOUS);
        }
    }
}

fn elf_options(binaries: &Binaries, object: &Path, root: &Path) {
    for name in ["bald", "bald-elf"] {
        for (flavor, formats) in [("ld.lld", &["binary"][..]), ("ld.bfd", &["binary", "ihex", "srec"][..])] {
            for format in formats {
                let output = root.join(format!("{name}-{flavor}-{format}"));
                ok(binaries
                    .linker(name)
                    .args(["-flavor", flavor, "--no-fork", "-e", "entry"])
                    .arg(object)
                    .arg(format!("--oformat={format}"))
                    .arg("-o")
                    .arg(&output));
                let data = bytes(&output);
                assert!(!data.is_empty() && !data.starts_with(b"\x7fELF"), "{name}: ignored {format}");
                if *format == "ihex" {
                    assert_eq!(data[0], b':');
                } else if *format == "srec" {
                    assert_eq!(data[0], b'S');
                }
            }
        }
        for (extra, path, success, label) in [
            (&[][..], "--fatal-warnings", true, "warning:"),
            (&["--fatal-warnings"][..], "--no-fatal-warnings", false, "error:"),
            (&[][..], "--no-warnings", true, "warning:"),
            (&["--no-warnings"][..], "quiet-output", true, ""),
        ] {
            let error = run(
                binaries
                    .linker(name)
                    .args(["--no-fork", "--warn-section-align"])
                    .args(extra)
                    .arg(object)
                    .args(["-e", "entry", "-o", path])
                    .current_dir(root),
                success,
            )
            .stderr;
            if label.is_empty() {
                assert!(error.is_empty(), "{error}");
            } else {
                assert!(error.contains(label), "{error}");
                if label == "warning:" {
                    assert!(!error.contains("error:"), "{error}");
                }
            }
        }
    }
    for (flags, enabled) in
        [(&["--cref"][..], true), (&["--cref", "--no-cref"][..], false), (&["--no-cref", "--cref"][..], true)]
    {
        let output = ok(binaries
            .linker("bald")
            .args(["--no-fork", "--cache=0"])
            .args(flags)
            .args(["-e", "entry"])
            .arg(object)
            .arg("-o")
            .arg(root.join("cref-output")));
        assert_eq!(output.contains("Cross Reference Table"), enabled);
    }
}

fn msvc_warnings(binaries: &Binaries, object: &Path, root: &Path) {
    for holder in ["--cache", "--lto-library", "--threads"] {
        let result = run(binaries.linker("bald").args(["-flavor", "link", "/invalid", holder, "--version"]), false);
        assert!(result.stderr.contains("unknown option /invalid") && result.stdout.is_empty(), "{}", result.stderr);
    }
    ok(binaries.linker("bald").args(["-flavor", "link", "/invalid", "--version"]));
    for wx in ["/WX", "/?wX", "-?WX"] {
        let command = |flags: &[&str], output: &str| {
            let mut command = binaries.linker("bald");
            command
                .args(["-flavor", "link"])
                .args(flags)
                .arg(object)
                .args(["/entry:entry", "/subsystem:console", "--no-fork"])
                .arg(format!("/out:{}", root.join(output).display()));
            command
        };
        let warning =
            run(&mut command(&["/WX:no", "--unknown", "--lto-library", wx], "warning-output.exe"), true).stderr;
        assert!(warning.contains("warning:") && !warning.contains("error:"), "{warning}");
        let error = fail(&mut command(&["--unknown", wx], "fatal-output.exe"));
        assert!(error.contains("error:") && !error.contains("warning:"), "{error}");
    }
}

fn rejects_wrong_inputs(binaries: &Binaries, inputs: &Inputs, root: &Path) {
    let output = root.join("previous-output");
    let msvc_out = format!("/out:{}", output.display());
    let msvc = &[msvc_out.as_str()][..];
    let gnu = &["-o", text(&output)][..];
    for flavor in ["ld.bfd", "gnu", "link", "darwin"] {
        for flags in [&["-mwasm32"][..], &["-m", "wasm32"][..]] {
            fs::write(&output, PREVIOUS).unwrap();
            fail(
                binaries
                    .linker("bald")
                    .args(["-flavor", flavor])
                    .args(flags)
                    .arg("--no-entry")
                    .arg(&inputs.wasm.object)
                    .args(if flavor == "link" { msvc } else { gnu }),
            );
            assert_eq!(bytes(&output), PREVIOUS, "{flavor} {flags:?}");
        }
    }
    for (flavor, name, flags, destination) in [
        (
            "darwin",
            "bald-macho",
            &["-static", "-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0"][..],
            gnu,
        ),
        ("link", "bald-pe", &["/entry:entry", "/subsystem:console"][..], msvc),
    ] {
        for other in inputs.all().into_iter().filter(|input| input.name != name && input.name != "bald-wasm") {
            fs::write(&output, PREVIOUS).unwrap();
            let error = fail(
                binaries.linker("bald").args(["-flavor", flavor]).args(flags).arg(&other.object).args(destination),
            );
            assert!(error.contains("this executable links"), "{error}");
            assert_eq!(bytes(&output), PREVIOUS, "{flavor}: damaged previous output");
        }
    }
    for name in ["bald-elf", "bald-macho", "bald-pe"] {
        for other in inputs.all().into_iter().filter(|input| input.name != name) {
            fs::write(&output, PREVIOUS).unwrap();
            let error = fail(binaries.linker(name).arg("--no-fork").arg(&other.object).args(gnu));
            assert!(error.contains("this executable links"), "{error}");
            assert_eq!(bytes(&output), PREVIOUS, "{name}: damaged previous output");
        }
        let error = fail(binaries.linker(name).args(["-mwasm32", "--no-entry"]));
        assert!(error.contains("use bald-wasm"), "{error}");
    }
    let bitcode = root.join("ambiguous.bc");
    ok(Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-emit-llvm", "-c"])
        .arg(&inputs.source)
        .arg("-o")
        .arg(&bitcode));
    let error = fail(binaries.linker("bald").arg("--lto-library=unused-runtime").arg(bitcode).args(gnu));
    assert!(error.contains("cannot infer the target object format") && error.contains("-flavor"), "{error}");
    let error = fail(binaries.linker("bald").arg("--lto-library=unused-runtime").arg(&inputs.elf.object).args(gnu));
    assert!(error.contains("--lto-library is not supported for ELF"), "{error}");
}

pub(super) fn check(binaries: &Binaries, inputs: &Inputs, root: &Path) {
    detected_formats(binaries, inputs, root);
    wasm_information(binaries, &inputs.wasm.object, root);
    gnu_driver(binaries, &inputs.pe.object, root);
    compatible_operands(binaries, &inputs.elf.object, root);
    diagnostic_operands(binaries, inputs, root);
    elf_options(binaries, &inputs.elf.object, root);
    msvc_warnings(binaries, &inputs.pe.object, root);
    rejects_wrong_inputs(binaries, inputs, root);
}
