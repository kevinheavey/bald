use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use serde_json::Value;

use super::{Binaries, Fixture, Inputs, bytes, fail, ok, remove, response, text};

fn link_args<'a>(fixture: &'a Fixture, output: &'a Path) -> Vec<&'a str> {
    let mut args = fixture.flags.to_vec();
    args.extend([text(&fixture.object), "-o", text(output)]);
    args
}

fn equivalent(binaries: &Binaries, fixture: &Fixture, output: &Path) {
    let args = link_args(fixture, output);
    ok(binaries.linker("bald").args(&args));
    let expected = bytes(output);
    remove(output);
    ok(binaries.linker(fixture.name).args(&args));
    assert_eq!(bytes(output), expected, "{} differs from universal bald", fixture.name);
    remove(output);
    let rsp = output.with_extension("rsp");
    ok(binaries.linker(fixture.name).arg(response(&rsp, &args)));
    assert_eq!(bytes(output), expected, "{} response file differs", fixture.name);
    let overrides = ["--cache=0", "--threads=2", "--no-incremental"];
    let configured = [overrides.as_slice(), args.as_slice()].concat();
    let rsp = response(&rsp, &configured);
    for name in ["bald", fixture.name] {
        for args in [configured.as_slice(), &[rsp.as_str()]] {
            ok(binaries.linker(name).args(args).envs([
                ("BALD_CACHE", "on"),
                ("BALD_THREADS", "4097"),
                ("BALD_INCREMENTAL", "bad"),
            ]));
        }
        let error = fail(
            binaries
                .linker(name)
                .args(fixture.flags)
                .arg(&fixture.object)
                .args(["-o", "--threads=2"])
                .env("BALD_THREADS", "4097")
                .current_dir(output.parent().unwrap()),
        );
        assert!(error.contains("BALD_THREADS"), "{error}");
    }
}

fn cache_options(binaries: &Binaries, fixture: &Fixture, output: &Path) {
    let first = output.with_file_name(format!("{}-first.cache", fixture.name));
    let second = output.with_file_name(format!("{}-second.cache", fixture.name));
    let rsp = output.with_extension("cache.rsp");
    let expected = bytes(output);
    let args = link_args(fixture, output);
    let first_assignment = format!("--cache={}", first.display());
    let second_assignment = format!("--cache={}", second.display());
    for name in ["bald", fixture.name] {
        ok(binaries.linker(name).env("BALD_CACHE", &first).args(&args).args(["--cache=0", "--cache", "0"]));
        assert_eq!(bytes(output), expected);
        assert!(!first.exists(), "{name}");
        for options in [
            ["--cache=0", "--cache", text(&first)].as_slice(),
            ["--cache", text(&first), "--cache=0"].as_slice(),
            [first_assignment.as_str(), second_assignment.as_str()].as_slice(),
        ] {
            let args = [args.as_slice(), options].concat();
            let rsp = response(&rsp, &args);
            for invocation in [args.as_slice(), &[rsp.as_str()]] {
                let error = fail(binaries.linker(name).args(invocation).env("BALD_CACHE", &first));
                assert!(error.contains("error[invalid-invocation]: conflicting --cache values"), "{error}");
                assert_eq!(bytes(output), expected, "{name}: {options:?}");
                assert!(!first.exists() && !second.exists());
            }
        }
    }
}

fn time_trace(binaries: &Binaries, name: &str, fixture: &Fixture, output: &Path) {
    let default = PathBuf::from(format!("{}.time-trace.json", output.display()));
    let first = output.with_file_name("first-trace.json");
    let chosen = output.with_file_name("chosen-trace.json");
    let first_flag = format!("--time-trace={}", first.display());
    let chosen_flag = format!("--time-trace={}", chosen.display());
    let command = || {
        let mut command = binaries.linker(name);
        command.args(link_args(fixture, output)).arg("--no-fork");
        command
    };
    ok(&mut command());
    let expected = bytes(output);
    for (flags, destination) in [
        (&["--time-trace"][..], &default),
        (&["--time-trace="][..], &default),
        (&[&first_flag, "--time-trace"][..], &default),
        (&[&first_flag, "--time-trace="][..], &default),
        (&["--time-trace", &chosen_flag][..], &chosen),
        (&[first_flag.as_str(), chosen_flag.as_str()][..], &chosen),
    ] {
        let paths = [&default, &first, &chosen];
        for path in paths {
            remove(path);
        }
        ok(command().args(flags));
        assert_eq!(bytes(output), expected, "{name}: timing changed the linked output");
        let trace: Value = serde_json::from_slice(&bytes(destination)).unwrap();
        assert!(trace["traceEvents"].as_array().is_some_and(|events| !events.is_empty()), "{name}: missing trace");
        assert_eq!(paths.into_iter().filter(|path| path.exists()).collect::<Vec<_>>(), [destination], "{flags:?}");
    }
}

fn cached_elf_selectors(binaries: &Binaries, fixture: &Fixture, output: &Path) {
    let root = output.parent().unwrap();
    for name in ["bald", fixture.name] {
        let cache = root.join(format!("{name}-{}.cache", fixture.name));
        let args = link_args(fixture, output);
        let cache_flag = format!("--cache={}", cache.display());
        let command = || {
            let mut command = binaries.linker(name);
            command.args(&args).args(["--incremental", &cache_flag]);
            command
        };
        ok(&mut command());
        ok(&mut command());
        let previous = bytes(output);
        let cached = bytes(&cache);
        let counts = root.join("symbol-counts.txt");
        let counts_arg = format!("--print-symbol-counts={}", counts.display());
        for selector in [
            &["--oformat=binary"][..],
            &["--oformat=elf64-x86-64"][..],
            &["-m", "elf_x86_64"][..],
            &["--filler=A5"][..],
            &["--physical-image-base=0x40000000"][..],
            &["--section-order=.text"][..],
            &["--section-order="][..],
            &["--section-align=.text=0x1000"][..],
            &["--spare-program-headers=2"][..],
            &["--discard-section=.text"][..],
            &["--no-discard-section=.text"][..],
            &[counts_arg.as_str()][..],
            &["--print-symbol-counts", text(&counts)][..],
        ] {
            let error = fail(binaries.linker(name).args(selector).args(&args).args(["--incremental", &cache_flag]));
            let option = if selector[0] == "-m" { "ELF -m" } else { selector[0].split('=').next().unwrap() };
            assert!(error.contains(option) && error.contains("requires ELF inputs"), "{error}");
            assert_eq!(bytes(output), previous, "{name}: misrouted output");
            assert_eq!(bytes(&cache), cached, "{name}: misrouted cache");
            assert!(!counts.exists(), "{name}: refused arguments wrote a report");
        }
        ok(&mut command());
        assert_eq!(bytes(output), previous);
    }
}

fn fixture_outputs(binaries: &Binaries, fixture: &Fixture, root: &Path) {
    let output = root.join(fixture.name);
    equivalent(binaries, fixture, &output);
    cache_options(binaries, fixture, &output);
    for name in ["bald", fixture.name] {
        time_trace(binaries, name, fixture, &root.join(format!("{}.linked", fixture.name)));
    }
    if fixture.name != "bald-elf" {
        let expected = bytes(&output);
        let object = text(&fixture.object);
        for option in [&["--lto-library=unused-runtime"][..], &["--lto-library", "unused-runtime"][..]] {
            for flags in [[option, fixture.flags].concat(), [fixture.flags, option].concat()] {
                ok(binaries.linker("bald").args(flags).args([object, "-o", text(&output)]));
                assert_eq!(bytes(&output), expected, "{}: override changed format", fixture.name);
            }
        }
        for name in ["bald", fixture.name] {
            let command = || {
                let mut command = binaries.linker(name);
                command.args(link_args(fixture, &output)).arg("--lto-adapter=helper");
                command
            };
            ok(command().args(["--lto-adapter", "helper"]).env("BALD_LTO_ADAPTER", ""));
            let error = fail(command().arg("--lto-adapter=other-helper"));
            assert!(error.contains("conflicting --lto-adapter values"), "{error}");
            assert_eq!(bytes(&output), expected);
        }
    }
    if fixture.name != "bald-wasm" {
        let dep = root.join(format!("{}.d", fixture.name));
        ok(binaries.linker(fixture.name).args(link_args(fixture, &output)).arg("--dependency-file").arg(&dep));
        assert!(
            fs::read_to_string(dep).unwrap().contains(text(&fixture.object)),
            "{}: missing dependency",
            fixture.name
        );
        for name in ["bald", fixture.name] {
            for literal in ["--personality=invalid", "--chroot=missing-root", "-mwasm32", "-mi386pep", "-arch"] {
                ok(binaries
                    .linker(name)
                    .args(fixture.flags)
                    .arg(&fixture.object)
                    .args(["-o", literal])
                    .current_dir(root));
                let path = root.join(literal);
                assert_eq!(bytes(&path)[..4], bytes(&output)[..4], "{name}: {literal} changed the format");
                remove(&path);
            }
        }
    }
    if matches!(fixture.name, "bald-macho" | "bald-pe") {
        cached_elf_selectors(binaries, fixture, &output);
    }
}

fn extract_replay(root: &Path) -> (PathBuf, Vec<String>) {
    ok(Command::new("tar").args(["-xf", "repro.tar"]).current_dir(root));
    let replay = root.join("repro");
    let text = fs::read_to_string(replay.join("replay.txt")).unwrap();
    // These fixtures use only unquoted replay words with portable file names.
    let args = text.lines().next().unwrap().split_whitespace().map(str::to_owned).collect();
    (replay, args)
}

fn standalone_replay(binaries: &Binaries, fixture: &Fixture, root: &Path) {
    fs::create_dir(root).unwrap();
    ok(binaries
        .linker(fixture.name)
        .args(fixture.flags)
        .arg(&fixture.object)
        .args(["-o", "image", "--reproduce=repro.tar"])
        .current_dir(root));
    let (replay, args) = extract_replay(root);
    let flavor = if fixture.flags.starts_with(&["--flavor"]) { &fixture.flags[..2] } else { &[][..] };
    // The replay names the layout the link chose, which may have come from
    // the environment or the inputs rather than the command line.
    let layout = args.len().checked_sub(2).map_or("", |at| args[at].as_str());
    assert!(matches!(layout, "--incremental" | "--no-incremental"), "{args:?}");
    assert_eq!(args, [&[fixture.name][..], flavor, &[layout, "@response.txt"]].concat());
    ok(binaries.linker(&args[0]).args(&args[1..]).current_dir(&replay));
    assert_eq!(bytes(&root.join("image")), bytes(&replay.join("image")));
}

fn msvc_environment(binaries: &Binaries, object: &Path, root: &Path) {
    for name in ["bald", "bald-pe"] {
        for indirect in [false, true] {
            let output = root.join(format!("{name}-{indirect}-environment.exe"));
            let out_arg = format!("/out:{}", output.display());
            let args = ["/entry:entry", "/nodefaultlib", &out_arg, text(object)];
            let mut command = binaries.linker(name);
            if indirect {
                let rsp = output.with_extension("rsp");
                let lines: Vec<_> = args.iter().map(|arg| format!("\"{arg}\"")).collect();
                fs::write(&rsp, lines.join("\n")).unwrap();
                command.arg(format!("@{}", rsp.display()));
            } else {
                command.args(args);
            }
            ok(command.envs([("LINK", "/DLL"), ("_LINK_", "/NOENTRY")]));
            let image = bytes(&output);
            let pe = u32::from_le_bytes(image[60..64].try_into().unwrap()) as usize;
            let characteristics = u16::from_le_bytes(image[pe + 22..pe + 24].try_into().unwrap());
            assert_ne!(characteristics & 0x2000, 0, "{name}: /DLL missing");
            assert_eq!(image[pe + 40..pe + 44], [0; 4], "{name}: /NOENTRY missing");
        }
        for (kind, flavor, input, mode) in
            [("automatic", &[][..], "LINK", "_LINK_"), ("explicit", &["--flavor", "lld-link"][..], "_LINK_", "LINK")]
        {
            let work = root.join(format!("{name}-{kind}-replay"));
            fs::create_dir(&work).unwrap();
            let env = [(input, format!("\"{}\"", object.display())), (mode, "/subsystem:console".to_owned())];
            ok(binaries
                .linker(name)
                .args(flavor)
                .args(["/entry:entry", "/nodefaultlib", "/out:image.exe", "--reproduce=repro.tar"])
                .current_dir(&work)
                .envs(env.clone()));
            let (replay, args) = extract_replay(&work);
            assert_eq!(args[args.len() - 2..], ["/lldignoreenv", "@response.txt"]);
            ok(binaries.linker(&args[0]).args(&args[1..]).current_dir(&replay).envs(env));
            assert_eq!(bytes(&work.join("image.exe")), bytes(&replay.join("image.exe")));
        }
    }
}

fn map_precedence(binaries: &Binaries, name: &str, input: &Path, root: &Path) {
    let output = root.join("map-output");
    let map = root.join("retained.map");
    for flavor in ["ld.bfd", "ld.lld"] {
        let command = || {
            let mut command = binaries.linker(name);
            command.args(["-flavor", flavor, "--no-fork", "--no-incremental"]).arg(input).args([
                "-e",
                "entry",
                "-o",
                text(&output),
            ]);
            command
        };
        let expected = ok(command().arg("--print-map"));
        assert!(!expected.is_empty());
        let first = format!("-Map={}", map.display());
        let long = format!("--Map={}", map.display());
        for file in [&["-Map", text(&map)][..], &["--Map", text(&map)][..], &[first.as_str()][..], &[long.as_str()][..]]
        {
            for file_last in [false, true] {
                let print = &["--print-map"][..];
                let args = if file_last { [print, file].concat() } else { [file, print].concat() };
                fs::write(&map, "previous map").unwrap();
                let file_wins = flavor == "ld.bfd" && file_last;
                assert_eq!(ok(command().args(&args)), if file_wins { "" } else { &expected }, "{args:?}");
                assert_eq!(fs::read_to_string(&map).unwrap(), if file_wins { &expected } else { "previous map" });
            }
        }
        let missing = format!("--Map={}", root.join("missing").join("map").display());
        let objects = format!("--Map={}", input.display());
        for args in [
            ["--Map=-", "--print-map"],
            ["--print-map", "--Map=-"],
            [missing.as_str(), "--print-map"],
            [objects.as_str(), "--print-map"],
        ] {
            assert_eq!(ok(command().args(args)), expected, "{args:?}");
        }
        fs::write(&map, "previous map").unwrap();
        let cache = format!("--cache={}", root.join(format!("{name}-{flavor}-map.cache")).display());
        for _ in 0..2 {
            let file_wins = flavor == "ld.bfd";
            assert_eq!(ok(command().args([&cache, "--print-map", &long])), if file_wins { "" } else { &expected });
            assert_eq!(fs::read_to_string(&map).unwrap(), if file_wins { &expected } else { "previous map" });
        }
    }
}

#[cfg(target_os = "linux")]
fn thread_policy(binaries: &Binaries, wasm: &Path, root: &Path) {
    if Command::new("strace").arg("--version").output().is_err() {
        eprintln!("skipping: strace is not available");
        return;
    }
    let output = root.join("thread-output");
    let trace = root.join("thread-starts.trace");
    let cache = format!("--cache={}", root.join("thread-cache").display());
    for (args, environment_threads, maximum) in [
        (&["--threads=1", "--cache=0"][..], "8", 0),
        (&["--no-threads", "--cache=0"][..], "8", 0),
        (&["--threads=2", "--no-threads", "--cache=0"][..], "8", 0),
        (&["--threads=1", cache.as_str()][..], "8", 1),
        (&["--threads=1", cache.as_str()][..], "8", 1),
        (&[cache.as_str()][..], "1", 1),
        (&["--threads=2", cache.as_str()][..], "1", 2),
    ] {
        ok(Command::new("strace")
            .args(["-f", "-qq", "-e", "trace=clone,clone3", "-o", text(&trace)])
            .arg(binaries.path("bald-wasm"))
            .args(["--no-entry", "--no-fork"])
            .args(args)
            .arg(wasm)
            .args(["-o", text(&output)])
            .env("BALD_THREADS", environment_threads));
        let started = fs::read_to_string(&trace)
            .unwrap()
            .lines()
            .filter(|line| {
                let Some((call, result)) = line.rsplit_once(" = ") else { return false };
                (call.contains("clone(")
                    || call.contains("clone3(")
                    || call.contains("<... clone resumed>")
                    || call.contains("<... clone3 resumed>"))
                    && result
                        .split_whitespace()
                        .next()
                        .and_then(|pid| pid.parse::<u32>().ok())
                        .is_some_and(|pid| pid > 0)
            })
            .count();
        assert!(started <= maximum, "{args:?}: started {started} threads (limit {maximum})");
    }
}

pub(super) fn check(binaries: &Binaries, inputs: &Inputs, root: &Path) {
    for fixture in inputs.all() {
        fixture_outputs(binaries, fixture, root);
    }
    standalone_replay(
        binaries,
        &Fixture {
            name: "bald-pe",
            object: inputs.pe.object.clone(),
            flags: &["--flavor", "ld.bfd", "--no-insert-timestamp", "-e", "entry"],
        },
        &root.join("replay-pe"),
    );
    standalone_replay(binaries, &inputs.wasm, &root.join("replay-wasm"));
    msvc_environment(binaries, &inputs.pe.object, root);
    let mingw = Fixture {
        name: "bald-pe",
        object: inputs.pe.object.clone(),
        flags: &["-flavor", "gnu", "-m", "i386pep", "-e", "entry"],
    };
    for name in ["bald", "bald-pe"] {
        time_trace(binaries, name, &mingw, &root.join("mingw.exe"));
    }
    for name in ["bald", "bald-elf"] {
        map_precedence(binaries, name, &inputs.elf.object, root);
    }
    #[cfg(target_os = "linux")]
    thread_policy(binaries, &inputs.wasm.object, root);
    let assembly = root.join("start.s");
    fs::write(&assembly, ".text\n.globl _start\n_start:\n mov $42, %edi\n mov $60, %eax\n syscall\n").unwrap();
    let fixture = Fixture { name: "bald-elf", object: root.join("start.o"), flags: &["--no-fork", "--quick-exit"] };
    ok(Command::new("clang")
        .args(["--target=x86_64-unknown-linux-gnu", "-c"])
        .arg(assembly)
        .arg("-o")
        .arg(&fixture.object));
    let output = root.join("program");
    equivalent(binaries, &fixture, &output);
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let (result, timed_out) = output_with_timeout(&mut Command::new(output), Duration::from_secs(10));
        assert!(!timed_out && result.status.code() == Some(42), "ELF program returned {}", result.status);
    }
}
