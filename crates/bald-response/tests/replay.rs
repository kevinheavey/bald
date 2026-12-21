//! Round-trip the reproducer's words through actual nested response files and
//! the expanded argv handoff, including the native-byte path on Unix.
use bald_response::Arguments;
use bald_response_bytes::quoting::write_argument;
use std::process::Command;

fn words(native: bool) -> Vec<Vec<u8>> {
    let alphabet = b"x\\\"' \t\n\r\x0b\x0c$`";
    let mut words = vec![Vec::new()];
    let mut start = 0;
    for _ in 0..3 {
        let end = words.len();
        for i in start..end {
            for &byte in alphabet {
                let mut next = words[i].clone();
                next.push(byte);
                words.push(next);
            }
        }
        start = end;
    }
    for n in [1, 2, 63, 64, 255, 4096] {
        for suffix in ["", "\"", " ", "é"] {
            let mut word = vec![b'\\'; n];
            word.extend(suffix.bytes());
            words.push(word);
        }
    }
    words.push(b"--bald-internal-native-file=ff".to_vec());
    if native {
        words.push(b"path with \"quotes\" and \\slashes\xff.o".to_vec());
        words.push(b"-rpath".to_vec());
        words.push(b"@missing\xff".to_vec());
    }
    words
}

// An overridden mode and an option-looking output filename must both leave
// the last effective quoting switch in control of the nested file.
fn switches(pe: bool) -> Vec<&'static str> {
    if pe {
        vec!["--rsp-quoting=posix", "--rsp-quoting=windows"]
    } else {
        vec!["--rsp-quoting=windows", "--rsp-quoting=posix", "-o", "--rsp-quoting=windows"]
    }
}

fn leading_flavor() {
    let load = |exe: &str, argv: &[&str]| {
        let mut child = Command::new(std::env::current_exe().unwrap());
        #[cfg(unix)]
        std::os::unix::process::CommandExt::arg0(&mut child, exe);
        let out = child
            .args(argv)
            .env("BALD_RESPONSE_REPLAY_CHILD", "flavor")
            .env_remove("LINK")
            .env_remove("_LINK_")
            .output()
            .unwrap();
        assert!(out.status.success(), "{exe} {argv:?} {out:?}");
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    };
    for (name, program) in [
        ("gnu", "ld.lld"),
        ("ld", "ld.lld"),
        ("ld.lld", "ld.lld"),
        ("ld.bfd", "ld.bfd"),
        ("link", "lld-link"),
        ("lld-link", "lld-link"),
        ("darwin", "ld64.lld"),
        ("ld64", "ld64.lld"),
        ("ld64.lld", "ld64.lld"),
        ("wasm", "wasm-ld"),
        ("ld-wasm", "wasm-ld"),
        ("wasm-ld", "wasm-ld"),
    ] {
        for value in [name.to_owned(), name.to_ascii_uppercase()] {
            assert_eq!(bald_response::flavor_program(&value), Some(program));
        }
    }
    for name in ["lld-gnu-bald-elf", "ld64.lld-bald-macho", "lld-link-bald-pe", "wasm-ld-bald-wasm", "bogus", ""] {
        assert_eq!(bald_response::flavor_program(name), None);
    }
    assert_eq!(load("bald", &["-flavor", "link", "/nologo", "a.obj"]), r#"lld-link ["/nologo", "a.obj"]"#);
    assert_eq!(load("bald", &["--flavor", "GNU", "e.o"]), r#"ld.lld ["e.o"]"#);
    assert_eq!(load("bald", &["e.o", "-flavor", "gnu"]), r#"unchanged ["e.o", "-flavor", "gnu"]"#);
    assert_eq!(load("bald", &["-flavor"]), "-flavor requires a linker name");
    assert!(load("bald", &["--flavor", "bogus"]).contains(r#"unknown --flavor "bogus""#));
    #[cfg(unix)]
    {
        assert_eq!(load("bald-pe.exe", &["--flavor", "ld.bfd", "-m", "i386pep"]), r#"ld.bfd ["-m", "i386pep"]"#);
        assert!(load("bald-elf", &["--flavor", "link"]).contains("bald-elf cannot use --flavor link"));
        assert!(load("bald-wasm-lto", &["-flavor", "ld64"]).contains("bald-wasm-lto cannot use -flavor ld64"));
    }
}

fn main() {
    // cargo nextest lists a binary's tests (`--list`), then runs each by name:
    // this harness is one test.
    if std::env::args().any(|arg| arg == "--list") {
        if !std::env::args().any(|arg| arg == "--ignored") {
            println!("main: test");
        }
        return;
    }
    if let Some(mode) = std::env::var_os("BALD_RESPONSE_REPLAY_CHILD") {
        if mode == "flavor" {
            match Arguments::load() {
                Ok(args) => {
                    let program = if args.program() == std::env::args_os().next().as_deref() {
                        "unchanged"
                    } else {
                        args.program().unwrap().to_str().unwrap()
                    };
                    println!("{program} {:?}", args.iter().collect::<Vec<_>>());
                }
                Err(error) => println!("{error}"),
            }
            return;
        }
        let actual = Arguments::load().unwrap();
        let snapshot = actual.iter().flat_map(|arg| arg.bytes().chain([0])).collect();
        let restored = Arguments::from_expanded(actual.program().map(ToOwned::to_owned), snapshot).unwrap();
        assert!(actual.iter().eq(restored.iter()));
        let mut argv: Vec<_> = actual.iter().collect();
        let mut parse = bald_native_argv::Parse::prepare(&mut argv);
        let expected = words(mode == "native");
        let prefix = switches(actual.program() == Some(std::ffi::OsStr::new("lld-link")));
        let words = argv.strip_prefix(prefix.as_slice()).expect("driver switches must survive expansion");
        assert_eq!(words.len(), expected.len());
        for (i, bytes) in expected.iter().enumerate() {
            let word = words[i];
            let path = parse.file(word).unwrap();
            let actual = path.as_ref().map_or(word.as_bytes(), |p| p.as_os_str().as_encoded_bytes());
            assert_eq!(actual, bytes, "word {i}");
        }
        parse.finish().unwrap();
        return;
    }
    leading_flavor();
    let dir = std::env::temp_dir().join(format!("bald-response-replay-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (driver, quoting) in
        [("ld.bfd", "posix"), ("ld.lld", "posix"), ("ld64.lld", "posix"), ("wasm-ld", "posix"), ("lld-link", "windows")]
    {
        let windows = quoting == "windows";
        for native in [false, true].into_iter().filter(|n| !n || cfg!(unix)) {
            let mut inner = b"\xef\xbb\xbf".to_vec();
            for word in words(native) {
                write_argument(&mut inner, &word, windows);
            }
            std::fs::write(dir.join("inner.rsp"), inner).unwrap();
            let outer = b"\"@inner.rsp\"\n".as_slice();
            #[cfg(unix)]
            let outer = if native {
                use std::os::unix::ffi::OsStrExt;
                let name = std::ffi::OsStr::from_bytes(b"inner\xff.rsp");
                match std::fs::copy(dir.join("inner.rsp"), dir.join(name)) {
                    Ok(_) => b"\"@inner\xff.rsp\"\n".as_slice(),
                    Err(error) if error.raw_os_error() == Some(libc::EILSEQ) => outer,
                    Err(error) => panic!("{error}"),
                }
            } else {
                outer
            };
            std::fs::write(dir.join("outer.rsp"), outer).unwrap();
            let output = Command::new(std::env::current_exe().unwrap())
                .current_dir(&dir)
                .args(["--flavor", driver])
                .args(switches(windows))
                .arg("@outer.rsp")
                .env("BALD_RESPONSE_REPLAY_CHILD", if native { "native" } else { "text" })
                .env_remove("LINK")
                .env_remove("_LINK_")
                .output()
                .unwrap();
            assert!(output.status.success(), "{driver} native={native}: {}", String::from_utf8_lossy(&output.stderr));
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
