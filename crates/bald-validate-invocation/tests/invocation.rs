#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_invocation::{Driver, Error, HashStyle, State, capture, capture_with};
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::Path;
use std::sync::Arc;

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
    assert_eq!(link.entry.as_deref(), Some("_start"));
    assert!(link.gc_sections && link.stripped && link.no_incremental && link.build_id == Default::default());
    assert_eq!(link.inputs.len(), 4);
    assert!(!link.inputs[0].state.static_only);
    assert!(link.inputs[1..].iter().all(|i| i.state.static_only));
    fs::write(cwd.join("file 2.rsp"), "end.o").unwrap();
    assert_ne!(capture(cwd, &raw).unwrap(), link);
    assert_eq!(link.responses[1].1.as_ref(), inner.as_bytes());
}

#[test]
fn every_input_scope_restores_all_three_positional_switches() {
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
                    let link =
                        capture_with(cwd, &args(&words), |p| Ok(p.as_os_str().as_encoded_bytes().to_vec())).unwrap();
                    assert_eq!(link.inputs.len(), 5);
                    let first = link.inputs[0].group;
                    assert!(first.is_some());
                    assert!(link.inputs[..3].iter().all(|i| i.group == first));
                    assert_eq!(link.inputs[3].group, None);
                    assert!(link.inputs[4].group.is_some() && link.inputs[4].group != first);
                    for (bits, i) in [a, b, c, b, a].into_iter().zip(&link.inputs) {
                        let state = State {
                            static_only: bits & 1 != 0,
                            as_needed: bits & 2 != 0,
                            whole_archive: bits & 4 != 0,
                        };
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
    let incomplete = capture_with(cwd, &argv, |p| {
        if p == shared.path { Ok(shared.bytes.to_vec()) } else { Err(io::Error::other("not recorded")) }
    });
    assert!(matches!(incomplete, Err(Error::Io(ref e)) if e.contains("a/libx.so")));
    let replay = capture_with(cwd, &argv, |p| {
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
        let link = capture_with(cwd, &argv, |_| Ok(vec![])).unwrap();
        assert_eq!(link.driver, driver);
        let expected = if driver == Driver::Gnu {
            ["/sdkdir", "/sdk/usr/lib", "/sdk/lib", "/sdk/lib64", "/abs"]
        } else {
            ["/sdk/dir", "/sdk/usr/lib", "/work/$SYSROOT/lib", "/work/${SYSROOT}/lib64", "/abs"]
        };
        assert_eq!(link.directories, expected.map(Path::new));
        let direct = if driver == Driver::Gnu { "/sdk/entry.o" } else { "/work/=/entry.o" };
        assert_eq!(link.inputs[0].path, Path::new(direct));
        assert_eq!(link.inputs[1].path, Path::new(expected[0]).join("chosen"));
    }
    let root = args(&["ld.bfd", "-L=x", "--sysroot", "/", "entry.o"]);
    let link = capture_with(cwd, &root, |_| Ok(vec![])).unwrap();
    assert_eq!(link.directories, [cwd.join("x")]);
}

#[test]
fn output_options_are_global_and_do_not_leak_into_search_state() {
    let argv = args(&[
        "bald-elf",
        "--flavor",
        "ld.lld",
        "--push-state",
        "--gc-sections",
        "--hash-style=gnu",
        "--no-dynamic-linker",
        "-pie",
        "-z",
        "pack-relative-relocs",
        "--pop-state",
        "--no-gc-sections",
        "--entry=_start",
        "--output=image",
        "entry.o",
    ]);
    let link = capture_with(Path::new("/work"), &argv, |_| Ok(vec![])).unwrap();
    assert_eq!(link.driver, Driver::Lld);
    assert_eq!(link.output, Path::new("/work/image"));
    assert_eq!(link.entry.as_deref(), Some("_start"));
    assert!(link.pie && link.relr && !link.gc_sections && !link.shared);
    assert_eq!(link.hash_style, Some(HashStyle::Gnu));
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
        "ld.lld -T script x.o",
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
        "ld.lld -shared -pie x.o",
        "ld.lld -pie -shared x.o",
        "ld.lld -nopie x.o",
        "ld.lld --nopie x.o",
        "ld.lld --no-build-id x.o",
        "ld.lld -undefined-version x.o",
        "ld.lld -export-dynamic-symbol=x x.o",
        "ld.bfd --incremental-full x.o",
        "ld.bfd --unknown x.o",
    ] {
        let argv = args(&raw.split_ascii_whitespace().collect::<Vec<_>>());
        assert!(matches!(capture_with(cwd, &argv, |_| Ok(vec![])), Err(Error::Unsupported(_))), "{raw}");
    }
    for flag in ["-r", "--relocatable"] {
        let argv = args(&["ld.lld", "-L.", "-lx", flag]);
        let cmd = capture_with(cwd, &argv, |path| {
            assert!(path.ends_with("libx.a"));
            Ok(b"\x7fELF".to_vec())
        })
        .unwrap();
        assert!(cmd.relocatable && cmd.inputs[0].state.static_only);
    }
    let argv = args(&["ld.bfd", "@input"]);
    for bad in ["@input", "a.o \"missing", "a.o\\", "'' x.o", "x.o\0 -s", "'\\escape'"] {
        let result = capture_with(cwd, &argv, |_| Ok(bad.as_bytes().to_vec()));
        assert!(matches!(result, Err(Error::Unsupported(_))), "{bad:?}");
    }
    let missing = |_: &Path| Err(io::ErrorKind::NotFound.into());
    assert!(matches!(capture_with(cwd, &argv, missing), Err(Error::Io(_))));
    assert!(matches!(capture_with(cwd, &args(&["ld.bfd", "-lx"]), |_| panic!()), Err(Error::Unsupported(_))));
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
fn inventory_only_switches_never_pass_the_strict_capture_path() {
    let cwd = Path::new("/work");
    for flag in ["--strip-debug", "-z text", "-z relro", "-z now", "-O1"] {
        let argv = args(&format!("ld.bfd {flag} entry.o").split_ascii_whitespace().collect::<Vec<_>>());
        let inventory = bald_validate_invocation::inventory_with(cwd, &argv, |_| Ok(vec![])).unwrap();
        assert_eq!(inventory.unchecked, [flag]);
        assert_eq!(inventory.inputs.len(), 1);
        assert!(matches!(capture_with(cwd, &argv, |_| Ok(vec![])), Err(Error::Unsupported(_))));
    }
}

#[test]
fn shared_metadata_and_stack_policy_come_from_the_invocation() {
    let cwd = Path::new("/work");
    let script = b"V1 { global: foo; local: *; };";
    for switches in [
        "-soname libfoo.so --version-script v.map",
        "--soname=libfoo.so --version-script=v.map",
        "-h libfoo.so --version-script v.map",
        "-soname=libfoo.so --version-script=v.map",
    ] {
        let command = format!("ld.lld -shared -z execstack {switches} -z noexecstack foo.o");
        let argv = args(&command.split_ascii_whitespace().collect::<Vec<_>>());
        let link =
            capture_with(cwd, &argv, |p| Ok(if p.ends_with("v.map") { script.to_vec() } else { vec![] })).unwrap();
        assert_eq!(link.soname.as_deref(), Some("libfoo.so"));
        assert_eq!(link.version_script, Some((cwd.join("v.map"), Arc::from(script.as_slice()))));
        assert_eq!(link.execstack, Some(false));
    }
    for raw in [
        "ld.bfd --version-script=v.map foo.o",
        "ld.lld -shared --version-script foo --version-script=bar foo.o",
        "ld.bfd -shared --soname= foo.o",
        "ld.lld -h libfoo.so foo.o",
    ] {
        let argv = args(&raw.split_ascii_whitespace().collect::<Vec<_>>());
        assert!(matches!(capture_with(cwd, &argv, |_| Ok(vec![])), Err(Error::Unsupported(_))));
    }
}

#[test]
fn compiler_interpreter_and_unwind_requests_are_explicit() {
    let args = args(&["ld.bfd", "-dynamic-linker", "/lib/ld-musl-x86_64.so.1", "--eh-frame-hdr", "-static", "entry.o"]);
    let link = capture_with(Path::new("/work"), &args, |_| Ok(vec![])).unwrap();
    assert_eq!(link.interpreter.as_deref(), Some("/lib/ld-musl-x86_64.so.1"));
    assert!(link.eh_frame_hdr);
}

#[test]
fn incremental_static_crt_accepts_relro_but_preserves_other_option_checks() {
    let check = |flags: &str| {
        let line = format!("ld.bfd -static --eh-frame-hdr -z relro {flags} crt.o");
        let argv = args(&line.split_whitespace().collect::<Vec<_>>());
        capture_with(Path::new("/work"), &argv, |_| Ok(vec![0]))
    };
    let cmd = check("--incremental").unwrap();
    assert_eq!(cmd.unchecked, ["-z relro"]);
    assert!(matches!(check(""), Err(Error::Unsupported(s)) if s.contains("explicit executable layout")));
    for extra in ["--gc-sections", "-s", "--gc-sections -s"] {
        assert!(check(&format!("--incremental {extra}")).unwrap().incremental_crt());
    }
    for other in ["-r", "-pie", "--no-eh-frame-hdr", "--strip-debug", "-z text", "-z now", "-O1"] {
        assert!(matches!(check(&format!("--incremental {other}")), Err(Error::Unsupported(_))), "{other}");
    }
}

#[test]
fn static_rust_flags_retain_their_image_obligations() {
    let cwd = Path::new("/test");
    let mut raw = args(&["ld.lld", "--no-incremental", "-z", "relro", "-z", "now", "-O1", "entry.o"]);
    let cmd = capture_with(cwd, &raw, |_| Ok(vec![0])).unwrap();
    assert_eq!(cmd.unchecked, ["-z relro", "-z now", "-O1"]);
    for other in ["-pie", "-shared", "-zlazy", "-O2"] {
        raw.push(other.into());
        assert!(matches!(capture_with(cwd, &raw, |_| Ok(vec![0])), Err(Error::Unsupported(_))), "{other}");
        raw.pop();
    }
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
    let cmd = capture_with(cwd, &args(&valid), read).unwrap();
    let mut pie = valid;
    pie[7] = "-pie";
    let executable = capture_with(cwd, &args(&pie), read).unwrap();
    assert!(executable.pie && executable.gcc_plugin.is_some());
    let toolchain = cmd.gcc_plugin.unwrap();
    assert_eq!(toolchain.plugin.1.as_ref(), b"/gcc/liblto_plugin.so");
    assert_eq!(toolchain.wrapper.1.as_ref(), b"/gcc/lto-wrapper");
    assert_eq!(cmd.inputs.len(), 3);
    for (i, bad) in [
        (0, "ld.lld"),
        (2, "/gcc/unrecognized.so"),
        (3, "-plugin-opt=/other/lto-wrapper"),
        (4, "-plugin-opt=-fresolution="),
        (5, "-plugin-opt=-pass-through=/sdk/other.a"),
        (6, "-plugin-opt=-pass-through=-lmissing"),
        (6, "-plugin-opt=save-temps"),
        (7, "-shared"),
    ] {
        let mut words = valid;
        words[i] = bad;
        assert!(matches!(capture_with(cwd, &args(&words), read), Err(Error::Unsupported(_))), "{bad}");
    }
    let missing = capture_with(cwd, &args(&valid), |path| {
        if path.ends_with("lto-wrapper") {
            return Err(io::ErrorKind::NotFound.into());
        }
        read(path)
    });
    assert!(matches!(missing, Err(Error::Io(_))));
}

#[test]
fn incremental_crt_requires_an_explicit_static_driver_profile() {
    let capture = |argv: &[OsString]| capture_with(Path::new("/test"), argv, |_| Ok(vec![0])).unwrap();
    let mut raw = args(&["ld.bfd", "-static", "--eh-frame-hdr", "--stats", "main.o"]);
    let implicit = capture(&raw);
    assert!(!implicit.incremental_crt() && !implicit.no_incremental);
    raw.push("--no-incremental".into());
    raw.push("--incremental".into());
    let incremental = capture(&raw);
    assert!(incremental.incremental_crt() && !incremental.no_incremental);
    for other in ["--no-incremental", "-pie", "-shared", "-r", "--no-eh-frame-hdr", "-q"] {
        raw.push(other.into());
        assert!(!capture(&raw).incremental_crt(), "{other}");
        raw.pop();
    }
    raw[0] = "ld.lld".into();
    assert!(!capture(&raw).incremental_crt());
    raw[0] = "ld.bfd".into();
    raw.extend(args(&["-Bdynamic", "another.o"]));
    assert!(!capture(&raw).incremental_crt());
}

#[test]
fn exact_allocator_export_arguments_are_inventory_only() {
    let cwd = Path::new("/test");
    let exports = ["--export-dynamic-symbol=free", "--export-dynamic-symbol=malloc_usable_size"];
    let mut raw = args(&["ld.bfd", "--no-incremental", "main.o"]);
    raw.extend(args(&exports));
    let inventory = |argv: &[_]| bald_validate_invocation::inventory_with(cwd, argv, |_| Ok(vec![0]));
    let link = inventory(&raw).unwrap();
    assert_eq!(link.unchecked, exports);
    assert!(!link.checkable_options());
    assert!(matches!(capture_with(cwd, &raw, |_| Ok(vec![0])), Err(Error::Unsupported(_))));
    for suffix in ["=", "=*", "-list=exports.txt", "=free,calloc"] {
        raw.push(format!("--export-dynamic-symbol{suffix}").into());
        assert!(matches!(inventory(&raw), Err(Error::Unsupported(_))));
        raw.pop();
    }
}

#[test]
fn mode_selection_uses_driver_and_argument_order() {
    for (argv, pie, shared) in [
        ("ld.bfd -shared -pie", true, false),
        ("ld.bfd -pie -shared", false, true),
        ("ld.bfd -shared -no-pie", false, false),
        ("ld.bfd -pie -shared -no-pie", false, false),
        ("ld.lld -pie -shared -no-pie", false, true),
        ("ld.lld -no-pie -shared", false, true),
        ("ld.bfd -pie --nopie", false, false),
        ("ld.bfd -shared -nopie --build-id --no-build-id", false, false),
    ] {
        let args: Vec<OsString> = argv.split_ascii_whitespace().chain(["x.o"]).map(Into::into).collect();
        let cmd = capture_with(Path::new("/work"), &args, |_| Ok(vec![1])).unwrap();
        assert_eq!((cmd.pie, cmd.shared), (pie, shared), "{argv}");
        assert_eq!(cmd.build_id, bald_validate_build_id::BuildId::default());
    }
}

#[test]
fn export_dynamic_follows_response_order_and_requires_a_hosted_executable() {
    let cwd = Path::new("/test");
    let read = |path: &Path| match path.to_str().unwrap() {
        "/test/rsp" => Ok(b"--export-dynamic --no-export-dynamic -E".to_vec()),
        "/test/lib.so" => Ok(b"\x7fELF____________\x03\0".to_vec()),
        _ => Ok(vec![0]),
    };
    let mut raw = args(&["ld.lld", "--no-incremental", "main.o", "@rsp"]);
    assert!(matches!(capture_with(cwd, &raw, read), Err(Error::Unsupported(_))));
    raw.extend(args(&["-pie", "--dynamic-linker=/lib/ld.so", "lib.so"]));
    let cmd = capture_with(cwd, &raw, read).unwrap();
    assert!(cmd.export_dynamic());
    assert_eq!(cmd.unchecked, ["--export-dynamic", "--no-export-dynamic", "-E"]);
    raw.extend(args(&["--no-export-dynamic", "--export-dynamic-symbol=callback"]));
    assert!(!capture_with(cwd, &raw, read).unwrap().export_dynamic());
    raw.push("--export-dynamic".into());
    assert!(capture_with(cwd, &raw, read).unwrap().export_dynamic());
    raw.push("--export-dynamic=foo".into());
    assert!(matches!(capture_with(cwd, &raw, read), Err(Error::Unsupported(_))));
}

#[test]
fn lld_pie_export_script_requires_a_hosted_exporting_link() {
    let cwd = Path::new("/test");
    let read = |path: &Path| match path.to_str().unwrap() {
        "/test/list" => Ok(b"{ global: prefix_*; local: *; };".to_vec()),
        "/test/lib.so" => Ok(b"\x7fELF____________\x03\0".to_vec()),
        _ => Ok(vec![0]),
    };
    let mut raw = args(&[
        "ld.lld",
        "--no-incremental",
        "-pie",
        "--dynamic-linker=/ld.so",
        "main.o",
        "lib.so",
        "--version-script=list",
        "--undefined-version",
    ]);
    assert!(matches!(capture_with(cwd, &raw, read), Err(Error::Unsupported(_))));
    raw.push("-export-dynamic".into());
    let cmd = capture_with(cwd, &raw, read).unwrap();
    assert!(cmd.export_dynamic());
    assert_eq!(cmd.version_script.unwrap().0, cwd.join("list"));
    raw.push("--no-export-dynamic".into());
    assert!(matches!(capture_with(cwd, &raw, read), Err(Error::Unsupported(_))));
}
