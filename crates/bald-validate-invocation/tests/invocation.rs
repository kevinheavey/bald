#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_invocation::{Driver, Error, Invocation, State, lookups};
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::Path;
use std::sync::Arc;

/// Look in the file system, as the recorder does.
fn capture(cwd: &Path, argv: &[OsString]) -> Result<Invocation, Error> {
    lookups(cwd, argv, |path| fs::read(path))
}

fn args(words: &[&str]) -> Vec<OsString> {
    words.iter().map(OsString::from).collect()
}

#[test]
fn nested_response_paths_are_relative_to_the_cwd_and_spliced_in_order() {
    let dir = tempfile::tempdir().unwrap();
    let cwd = dir.path();
    fs::create_dir(cwd.join("sub")).unwrap();
    let outer = "\u{feff}-static --build-id --gc-sections\r\n-e _start '@file 2.rsp' -o app\\ name";
    let inner = r#"-L'some 'dir -l:custom.a "hello \"you\".o" --build-id=none --no-incremental"#;
    fs::write(cwd.join("sub/outer.rsp"), outer).unwrap();
    fs::write(cwd.join("file 2.rsp"), inner).unwrap();
    fs::create_dir(cwd.join("some dir")).unwrap();
    for file in ["start.o", "some dir/custom.a", "hello \"you\".o", "end.o"] {
        fs::write(cwd.join(file), file).unwrap();
    }
    let raw = args(&["/opt/bald", "--flavor", "ld.bfd", "start.o", "@sub/outer.rsp", "end.o", "-s"]);
    let link = capture(cwd, &raw).unwrap();
    assert_eq!(link.driver, Driver::Gnu);
    assert_eq!(link.argv, raw);
    assert_eq!(link.responses[0].0, cwd.join("sub/outer.rsp"));
    assert_eq!(link.responses[0].1.as_ref(), outer.as_bytes());
    assert_eq!(link.responses[1].0, cwd.join("file 2.rsp"));
    assert_eq!(link.responses[1].1.as_ref(), inner.as_bytes());
    assert_eq!(
        link.expanded,
        [
            "start.o",
            "-static",
            "--build-id",
            "--gc-sections",
            "-e",
            "_start",
            "-Lsome dir",
            "-l:custom.a",
            "hello \"you\".o",
            "--build-id=none",
            "--no-incremental",
            "-o",
            "app name",
            "end.o",
            "-s",
        ]
    );
    assert_eq!(link.output, cwd.join("app name"));
    assert_eq!(link.inputs.len(), 4);
    assert!(!link.inputs[0].state.static_only);
    assert!(link.inputs[1..].iter().all(|i| i.state.static_only));
    fs::write(cwd.join("file 2.rsp"), "end.o").unwrap();
    assert_ne!(capture(cwd, &raw).unwrap(), link);
    assert_eq!(link.responses[1].1.as_ref(), inner.as_bytes());
}

#[test]
fn every_input_scope_restores_the_positional_switches() {
    let cwd = Path::new("/project");
    let switches = |bits| {
        [
            if bits & 1 == 0 { "-Bdynamic" } else { "-Bstatic" },
            if bits & 2 == 0 { "--no-as-needed" } else { "--as-needed" },
            if bits & 4 == 0 { "--no-whole-archive" } else { "--whole-archive" },
        ]
    };
    for driver in ["ld.bfd", "ld.lld"] {
        for a in 0..8 {
            for b in 0..8 {
                for c in 0..8 {
                    let mut words = vec![driver, "--start-group"];
                    for level in [a, b, c] {
                        words.extend(switches(level));
                        words.extend(["-lx", "--push-state"]);
                    }
                    words.extend([
                        "--pop-state",
                        "--end-group",
                        "--pop-state",
                        "-l",
                        "x",
                        "--pop-state",
                        "--start-group",
                        "--library=x",
                        "--end-group",
                        "-Llibs",
                    ]);
                    let link = lookups(cwd, &args(&words), |p| Ok(p.as_os_str().as_encoded_bytes().to_vec())).unwrap();
                    assert_eq!(link.inputs.len(), 5);
                    let first = link.inputs[0].group;
                    assert!(first.is_some());
                    assert!(link.inputs[..3].iter().all(|i| i.group == first));
                    assert_eq!(link.inputs[3].group, None);
                    assert!(link.inputs[4].group.is_some() && link.inputs[4].group != first);
                    for (bits, i) in [a, b, c, b, a].into_iter().zip(&link.inputs) {
                        let state = State { static_only: bits & 1 != 0, whole_archive: bits & 4 != 0 };
                        assert_eq!(i.state, state);
                        assert_eq!(i.path, cwd.join(if state.static_only { "libs/libx.a" } else { "libs/libx.so" }));
                        assert!(i.missing.is_empty());
                    }
                    assert!(Arc::ptr_eq(&link.inputs[0].bytes, &link.inputs[4].bytes));
                }
            }
        }
    }
}

#[test]
fn all_earlier_candidates_are_obligations_including_shared_before_static() {
    let dir = tempfile::tempdir().unwrap();
    let cwd = dir.path();
    for d in ["a", "b", "c"] {
        fs::create_dir(cwd.join(d)).unwrap();
    }
    fs::write(cwd.join("b/libx.a"), "B").unwrap();
    fs::write(cwd.join("c/libx.so"), "C").unwrap();
    let argv = args(&["ld.bfd", "-lx", "-Bstatic", "-lx", "-L", "a", "--library-path=b", "-Lc"]);
    let before = capture(cwd, &argv).unwrap();
    let [shared, archive] = &before.inputs[..] else { panic!() };
    assert_eq!(shared.path, cwd.join("b/libx.a"));
    assert_eq!(archive.path, shared.path);
    assert_eq!(shared.missing, ["a/libx.so", "a/libx.a", "b/libx.so"].map(|p| cwd.join(p)));
    assert_eq!(archive.missing, [cwd.join("a/libx.a")]);
    let incomplete = lookups(cwd, &argv, |p| {
        if p == shared.path { Ok(shared.bytes.to_vec()) } else { Err(io::Error::other("not recorded")) }
    });
    assert!(matches!(incomplete, Err(Error::Io(ref e)) if e.contains("a/libx.so")));
    let replay = lookups(cwd, &argv, |p| {
        if p == shared.path {
            Ok(shared.bytes.to_vec())
        } else if shared.missing.iter().any(|m| m == p) {
            Err(io::ErrorKind::NotFound.into())
        } else {
            panic!("unexpected lookup {}", p.display())
        }
    })
    .unwrap();
    assert_eq!(before, replay);
    fs::write(cwd.join("a/libx.so"), "A").unwrap();
    let after = capture(cwd, &argv).unwrap();
    assert_eq!(after.inputs[0].bytes.as_ref(), b"A");
    assert_eq!(after.inputs[1].bytes.as_ref(), b"B");
    assert_ne!(after, before);
    fs::write(cwd.join("b/libx.a"), "X").unwrap();
    assert_ne!(capture(cwd, &argv).unwrap(), after);
}

#[test]
fn driver_controls_sysroot_markers_and_relative_suffixes() {
    let cwd = Path::new("/work");
    for (name, driver) in [
        ("ld.bfd", Driver::Gnu),
        ("x86_64-linux-gnu-ld.bfd", Driver::Gnu),
        ("ld", Driver::Lld),
        ("ld.lld", Driver::Lld),
        ("bald-elf", Driver::Lld),
    ] {
        let argv = args(&[
            name,
            "=/entry.o",
            "-L=dir",
            "-L=/usr/lib",
            "-L$SYSROOT/lib",
            "-L${SYSROOT}/lib64",
            "-L/abs",
            "--sysroot=/sdk",
            "-static",
            "-l:chosen",
        ]);
        let link = lookups(cwd, &argv, |_| Ok(vec![])).unwrap();
        assert_eq!(link.driver, driver);
        let expected = if driver == Driver::Gnu {
            ["/sdkdir", "/sdk/usr/lib", "/sdk/lib", "/work/${SYSROOT}/lib64", "/abs"]
        } else {
            ["/sdk/dir", "/sdk/usr/lib", "/work/$SYSROOT/lib", "/work/${SYSROOT}/lib64", "/abs"]
        };
        assert_eq!(link.directories, expected.map(Path::new));
        let direct = if driver == Driver::Gnu { "/sdk/entry.o" } else { "/work/=/entry.o" };
        assert_eq!(link.inputs[0].path, Path::new(direct));
        assert_eq!(link.inputs[1].path, Path::new(expected[0]).join("chosen"));
    }
    let root = args(&["ld.bfd", "-L=x", "--sysroot", "/", "entry.o"]);
    let link = lookups(cwd, &root, |_| Ok(vec![])).unwrap();
    assert_eq!(link.directories, [cwd.join("x")]);
}

#[test]
fn no_best_effort_expansion_or_search_on_incomplete_inputs() {
    let cwd = Path::new("/work");
    for raw in [
        "unrecognized x.o",
        "bald --flavor link x.o",
        "ld.bfd -m aarch64linux x.o",
        "ld.bfd --plugin=foo x.o",
        "ld.bfd -lto-O2 x.o",
        "ld.lld -library=foo x.o",
        "ld.bfd @-",
        "ld.bfd @@file",
        "ld.lld --pop-state x.o",
        "ld.bfd --push-state x.o",
        "ld.bfd --start-group x.o",
        "ld.lld --start-group --start-group x.o --end-group --end-group",
        "ld.bfd --end-group x.o",
        "ld.lld --sysroot",
        "ld.bfd -L",
        "ld.bfd -l",
        "ld.bfd -l:",
        "ld.lld --entry=",
        "ld.lld -o=x x.o",
        "ld.lld --version-script foo --version-script=bar x.o",
        "ld.lld --dynamic-list=x x.o",
        "ld.lld -nopie x.o",
        "ld.lld --nopie x.o",
        "ld.lld --no-build-id x.o",
        "ld.lld -undefined-version x.o",
        "ld.lld -export-dynamic-symbol=x x.o",
        "ld.bfd --incremental-full x.o",
        "ld.bfd --unknown x.o",
    ] {
        let argv = args(&raw.split_ascii_whitespace().collect::<Vec<_>>());
        assert!(matches!(lookups(cwd, &argv, |_| Ok(vec![])), Err(Error::Unsupported(_))), "{raw}");
    }
    for flag in ["-r", "--relocatable"] {
        let argv = args(&["ld.lld", "-L.", "-lx", flag]);
        let cmd = lookups(cwd, &argv, |path| {
            assert!(path.ends_with("libx.a"));
            Ok(b"\x7fELF".to_vec())
        })
        .unwrap();
        assert!(cmd.inputs[0].state.static_only);
    }
    let argv = args(&["ld.bfd", "@input"]);
    for bad in ["@input", "a.o \"missing", "a.o\\", "'' x.o", "x.o\0 -s", "'\\escape'"] {
        let result = lookups(cwd, &argv, |_| Ok(bad.as_bytes().to_vec()));
        assert!(matches!(result, Err(Error::Unsupported(_))), "{bad:?}");
    }
    let missing = |_: &Path| Err::<Vec<u8>, _>(io::ErrorKind::NotFound.into());
    assert!(matches!(lookups(cwd, &argv, missing), Err(Error::Io(_))));
    assert!(matches!(
        lookups(cwd, &args(&["ld.bfd", "-lx"]), |_| -> io::Result<Vec<u8>> { panic!() }),
        Err(Error::Unsupported(_))
    ));
}

#[test]
#[cfg(target_arch = "x86_64")]
fn thin_archive_members_are_snapshotted_relative_to_the_archive() {
    use std::process::Command;

    let dir = tempfile::tempdir().unwrap();
    let cwd = dir.path();
    fs::create_dir(cwd.join("lib")).unwrap();
    fs::create_dir(cwd.join("objects")).unwrap();
    for (name, value) in [("one", 1), ("two", 2)] {
        let source = format!(".global {name}\n{name}: .byte {value}\n");
        fs::write(cwd.join("input.s"), source).unwrap();
        let as_result = Command::new("as")
            .current_dir(cwd)
            .args(["--64", "-o", &format!("objects/{name}.o"), "input.s"])
            .status()
            .unwrap();
        assert!(as_result.success());
    }
    let ar_result = Command::new("ar")
        .current_dir(cwd.join("lib"))
        .args(["crsT", "libpick.a", "../objects/one.o", "../objects/two.o", "../objects/one.o"])
        .status()
        .unwrap();
    assert!(ar_result.success());
    let argv = args(&["ld.lld", "-static", "-Llib", "-lpick"]);
    let link = capture(cwd, &argv).unwrap();
    let [a, b, repeated] = &link.inputs[0].thin[..] else { panic!() };
    assert_eq!(a.as_ref(), fs::read(cwd.join("objects/one.o")).unwrap());
    assert_eq!(b.as_ref(), fs::read(cwd.join("objects/two.o")).unwrap());
    assert!(Arc::ptr_eq(a, repeated));
    fs::remove_file(cwd.join("objects/two.o")).unwrap();
    assert!(matches!(capture(cwd, &argv), Err(Error::Io(ref e)) if e.contains("two.o")));
}

#[test]
fn gcc_plugin_requires_its_driver_protocol_and_matching_operands() {
    let cwd = Path::new("/cwd");
    let valid = [
        "ld.bfd",
        "-plugin",
        "/gcc/liblto_plugin.so",
        "-plugin-opt=/gcc/lto-wrapper",
        "-plugin-opt=-fresolution=/tmp/driver.res",
        "-plugin-opt=-pass-through=/sdk/libgcc.a",
        "-plugin-opt=-pass-through=-lc",
        "-static",
        "--no-incremental",
        "-L/sdk",
        "entry.o",
        "/sdk/libgcc.a",
        "-lc",
    ];
    let read = |path: &Path| Ok(path.as_os_str().as_encoded_bytes().to_vec());
    let mut seen = Vec::new();
    let cmd = lookups(cwd, &args(&valid), |path| {
        seen.push(path.to_owned());
        read(path)
    })
    .unwrap();
    assert_eq!(seen[..2], ["/gcc/liblto_plugin.so", "/gcc/lto-wrapper"].map(Path::new));
    assert_eq!(cmd.inputs.len(), 3);
    for (i, bad) in [
        (0, "ld.lld"),
        (2, "/gcc/unrecognized.so"),
        (3, "-plugin-opt=/other/lto-wrapper"),
        (4, "-plugin-opt=-fresolution="),
        (5, "-plugin-opt=-pass-through=/sdk/other.a"),
        (6, "-plugin-opt=-pass-through=-lmissing"),
        (6, "-plugin-opt=save-temps"),
        (7, "--chroot=/root"),
    ] {
        let mut words = valid;
        words[i] = bad;
        assert!(matches!(lookups(cwd, &args(&words), read), Err(Error::Unsupported(_))), "{bad}");
    }
    let missing = lookups(cwd, &args(&valid), |path| {
        if path.ends_with("lto-wrapper") {
            return Err(io::ErrorKind::NotFound.into());
        }
        read(path)
    });
    assert!(matches!(missing, Err(Error::Io(_))));
}

#[test]
fn a_file_named_like_an_option_is_an_input() {
    let words = args(&["ld.lld", "-rpath", "x", "--rpath", "y", "--rpath=z", "e", "undefined", "-o", "app"]);
    let cmd = lookups(Path::new("/work"), &words, |path| Ok(path.as_os_str().as_encoded_bytes().to_vec())).unwrap();
    assert_eq!(cmd.inputs.iter().map(|i| &*i.path).collect::<Vec<_>>(), ["/work/e", "/work/undefined"].map(Path::new));
}

/// LLD's `--reproduce` writes such options as the link had them, often as two words.
#[test]
fn values_can_follow_an_equals_sign_or_stand_alone() {
    let cwd = Path::new("/project");
    for (option, value) in [
        ("--hash-style", "gnu"),
        ("--image-base", "0x500000"),
        ("--keep-unique", "f"),
        ("--export-dynamic-symbol", "f"),
        ("--pack-dyn-relocs", "relr"),
        ("--threads", "1"),
    ] {
        for words in [vec![format!("{option}={value}")], vec![option.into(), value.into()]] {
            let mut argv = args(&["ld.lld", "a.o"]);
            argv.extend(words.iter().map(OsString::from));
            argv.extend(args(&["b.o", "-o", "app"]));
            let link = lookups(cwd, &argv, |_| Ok(Vec::new())).unwrap_or_else(|error| panic!("{words:?}: {error}"));
            assert_eq!(link.inputs.len(), 2, "{words:?}");
        }
        let argv = args(&["ld.lld", "a.o", option]);
        assert!(lookups(cwd, &argv, |_| Ok(Vec::new())).is_err(), "{option} without a value");
    }
    for option in ["-image-base", "-export-dynamic-symbol", "-pack-dyn-relocs", "-threads"] {
        let argv = args(&["ld.lld", "a.o", option, "1"]);
        assert!(lookups(cwd, &argv, |_| Ok(Vec::new())).is_err(), "{option} needs two dashes");
    }
}

/// `--reproduce` spells `-static` as `--Bstatic`.
#[test]
fn both_spellings_of_static_and_dynamic_set_the_state() {
    for (words, expected) in [("-Bstatic --Bdynamic", false), ("--Bstatic", true), ("--Bdynamic -Bstatic", true)] {
        let argv = [args(&["ld.lld"]), args(&words.split(' ').collect::<Vec<_>>()), args(&["a.o"])].concat();
        let link = lookups(Path::new("/project"), &argv, |_| Ok(Vec::new())).unwrap();
        assert_eq!(link.inputs[0].state.static_only, expected, "{words}");
    }
}
