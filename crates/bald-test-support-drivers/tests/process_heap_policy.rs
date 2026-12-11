#[test]
#[ignore = "requires prebuilt bald, bald-elf, and bald-wasm binaries"]
fn process_heap_policy() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    glibc::check();
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    eprintln!("skipping: process heap policy requires Linux/glibc");
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
mod glibc {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Duration;

    use bald_test_support_base::elf_core::output_ok;
    use bald_test_support_base::fs::make_file_link;
    use bald_test_support_drivers::output_with_timeout;

    const SCRUB_PREFIXES: &[&str] = &[
        "BALD_",
        "WILD_",
        "RELD_",
        "RAYON_",
        "OMP_",
        "GOMP_",
        "MALLOC_",
        "MIMALLOC_",
        "JEMALLOC_",
        "KMP_",
        "MOLD_",
        "DYLD_",
        "Malloc",
    ];
    const SCRUB_EXACT: &[&str] = &[
        "CARGO_MAKEFLAGS",
        "GLIBC_TUNABLES",
        "LD_BIND_NOW",
        "LD_LIBRARY_PATH",
        "LD_PRELOAD",
        "MAKEFLAGS",
        "MFLAGS",
        "NUM_JOBS",
        "RUST_BACKTRACE",
        "RUST_LIB_BACKTRACE",
        "RUST_MIN_STACK",
    ];

    struct Probe {
        library: PathBuf,
        log: PathBuf,
    }

    impl Probe {
        fn run(&self, command: &mut Command, seconds: u64, success: bool) {
            match fs::remove_file(&self.log) {
                Ok(()) => (),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                Err(error) => panic!("clear {}: {error}", self.log.display()),
            }
            for (key, _) in std::env::vars_os() {
                if key.to_str().is_some_and(|name| {
                    SCRUB_EXACT.contains(&name) || SCRUB_PREFIXES.iter().any(|prefix| name.starts_with(prefix))
                }) {
                    command.env_remove(key);
                }
            }
            command
                .env("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0")
                .env("LANG", "C")
                .env("LC_ALL", "C")
                .env("TZ", "UTC")
                .env("LD_PRELOAD", &self.library)
                .env("HEAP_POLICY_LOG", &self.log);
            let (output, timed_out) = output_with_timeout(command, Duration::from_secs(seconds));
            assert!(
                !timed_out && output.status.code().is_some() && output.status.success() == success,
                "{command:?}: timed out={timed_out}, status={}\n{}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            );
        }

        fn check_calls(&self, command: &Command, arena: bool) {
            let calls = fs::read_to_string(&self.log)
                .unwrap_or_else(|error| panic!("{command:?}: no malloc policy log: {error}"));
            let mut expected = vec!["mmap=1073741824", "trim=2147483647"];
            if arena {
                expected.push("arena=1");
            }
            assert_eq!(calls.lines().collect::<Vec<_>>(), expected, "{command:?}");
        }
    }

    pub(super) fn check() {
        let directory = PathBuf::from(std::env::var_os("BALD_TEST_RELEASE_DIR").expect("set BALD_TEST_RELEASE_DIR"))
            .canonicalize()
            .expect("locate release binaries");
        let work = tempfile::tempdir().unwrap();
        let root = work.path();
        let probe = prepare_probe(root);
        let bald = directory.join("bald");
        let wasm = directory.join("bald-wasm");
        let alias = root.join("wasm-ld");
        make_file_link(&bald, &alias).unwrap();
        let version_cases: [(&Path, &[&str]); 6] = [
            (&wasm, &[]),
            (&bald, &["-flavor", "wasm"]),
            (&bald, &["-mwasm32"]),
            (&bald, &["-m", "wasm64"]),
            (&alias, &[]),
            (&bald, &[]),
        ];
        for (binary, arguments) in version_cases {
            let mut command = Command::new(binary);
            command.args(arguments).arg("--version");
            probe.run(&mut command, 10, true);
            // The retention calls prove this binary actually loaded the observer.
            probe.check_calls(&command, false);
        }

        let source = root.join("entry.c");
        let object = root.join("entry.o");
        fs::write(&source, "int entry(void) { return 0; }\n").unwrap();
        output_ok(Command::new("cc").arg("-c").arg(&source).arg("-o").arg(&object), "compile native entry");
        for binary in [bald, directory.join("bald-elf")] {
            let mut command = Command::new(binary);
            command.args(["--no-fork", "-e", "entry"]).arg(&object).arg("-o").arg(root.join("native"));
            probe.run(&mut command, 10, true);
            probe.check_calls(&command, true);
        }

        let object = root.join("native.o");
        fs::write(&object, b"\0asm\x01\0\0\0\0\x09\x07linking\x02").unwrap();
        let bitcode = root.join("later.o");
        // Invalid LLVM bitcode starts the LTO path without producing an image.
        fs::write(&bitcode, b"BC\xc0\xde").unwrap();
        let output = root.join("output.wasm");
        for (mixed, serial) in [(false, false), (true, false), (true, true)] {
            fs::write(&output, b"previous output").unwrap();
            let mut command = Command::new(&wasm);
            command.arg("--no-entry").arg(&object);
            if mixed {
                command.arg(&bitcode);
            }
            if serial {
                command.args(["--threads=8", "--thinlto-jobs=1"]);
            }
            command.arg("-o").arg(&output);
            probe.run(&mut command, 30, !mixed);
            if mixed {
                assert_eq!(fs::read(&output).unwrap(), b"previous output", "{command:?}");
            }
            probe.check_calls(&command, !mixed || serial);
        }
    }

    fn prepare_probe(root: &Path) -> Probe {
        let source = root.join("probe.c");
        let library = root.join("probe.so");
        fs::write(&source, include_str!("fixtures/heap_policy_probe.c")).unwrap();
        output_ok(
            Command::new("cc").args(["-shared", "-fPIC", "-O2"]).arg(&source).args(["-ldl", "-o"]).arg(&library),
            "compile mallopt observer",
        );
        Probe { library, log: root.join("calls") }
    }
}
