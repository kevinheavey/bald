#![cfg(unix)]

use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lto {
    Gcc,
    Llvm,
    Disabled,
}

struct Install {
    bin: PathBuf,
    directory: tempfile::TempDir,
    lto: Lto,
}

impl Install {
    fn new() -> Self {
        let bin = std::env::var_os("BALD_TEST_INSTALLED_LINKERS").expect("set BALD_TEST_INSTALLED_LINKERS");
        let bin = Path::new(&bin).canonicalize().unwrap_or_else(|error| panic!("{bin:?}: {error}"));
        let lto = match std::env::var("BALD_TEST_INSTALLED_LTO").as_deref() {
            Err(std::env::VarError::NotPresent) | Ok("gcc") => Lto::Gcc,
            Ok("llvm") => Lto::Llvm,
            Ok("disabled") => Lto::Disabled,
            other => panic!("BALD_TEST_INSTALLED_LTO must be gcc, llvm, or disabled: {other:?}"),
        };
        Self { bin, directory: tempfile::tempdir().unwrap(), lto }
    }

    fn local(&self, file: impl AsRef<Path>) -> PathBuf {
        self.directory.path().join(file)
    }

    fn command(&self, program: impl AsRef<Path>) -> Command {
        let mut command = Command::new(program.as_ref());
        command.current_dir(self.directory.path()).env("BALD_CACHE", "0").env("XDG_CACHE_HOME", self.local("cache"));
        command
    }

    fn run(&self, command: &mut Command) -> Output {
        let output = self.output(command);
        assert!(
            output.status.success(),
            "{command:?}: {}\n{}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        output
    }

    fn output(&self, command: &mut Command) -> Output {
        let (output, timed_out) = output_with_timeout(command, Duration::from_secs(180));
        assert!(!timed_out, "{command:?} timed out");
        output
    }

    fn alias(&self, directory: &str, binary: &str, name: &str) -> PathBuf {
        let directory = self.local(directory);
        fs::create_dir_all(&directory).unwrap();
        let path = directory.join(name);
        symlink(self.bin.join(binary), &path).unwrap();
        path
    }

    fn magic(&self, file: impl AsRef<Path>, expected: &[u8]) {
        let path = self.local(file);
        let bytes = fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        assert!(bytes.starts_with(expected), "{} does not start with {expected:02x?}", path.display());
    }

    fn hello(&self, program: &str) {
        let output = self.run(&mut self.command(self.local(program)));
        assert_eq!(String::from_utf8_lossy(&output.stdout).trim_end(), "hello", "{program}");
    }

    fn help_and_version(&self) {
        let mut programs = vec!["bald", "bald-elf", "bald-macho", "bald-pe", "bald-wasm", "bald-lto-build"];
        if self.lto != Lto::Disabled {
            programs.push("bald-wasm-lto");
        }
        for name in programs {
            let binary = self.bin.join(name);
            let version = self.run(self.command(&binary).arg("--version"));
            assert!(!String::from_utf8_lossy(&version.stdout).trim().is_empty(), "{name} --version printed nothing");
            let help = self.run(self.command(&binary).arg("--help"));
            let expected = match name {
                "bald-wasm-lto" => "bald-wasm",
                "bald-lto-build" => "Build",
                _ => name,
            };
            assert!(
                help.stdout.starts_with(expected.as_bytes()),
                "{name} --help: {}",
                String::from_utf8_lossy(&help.stdout),
            );
        }
    }

    fn elf(&self) {
        fs::write(self.local("hello.c"), "#include <stdio.h>\nint main(void) { puts(\"hello\"); return 0; }\n")
            .unwrap();
        self.run(self.command("gcc").args(["-c", "hello.c", "-o", "hello.o"]));
        self.run(self.command("gcc").args(["-flto", "-c", "hello.c", "-o", "hello-gcc-lto.o"]));
        for linker in ["bald", "bald-elf"] {
            self.alias(linker, linker, "ld");
            let gcc = || {
                let mut command = self.command("gcc");
                command.args(["-B", &format!("{linker}/")]);
                command
            };
            let version = self.run(gcc().args(["-Wl,--version", "hello.o", "-o", "unused"]));
            assert!(String::from_utf8_lossy(&version.stdout).contains("(bald-"), "gcc did not find {linker}");
            let native = format!("hello-{linker}");
            self.run(gcc().args(["hello.o", "-o", &native]));
            self.hello(&native);

            let lto = format!("lto-{linker}");
            let mut command = gcc();
            command.args(["-flto", "hello-gcc-lto.o", "-o", &lto]);
            if self.lto == Lto::Disabled {
                let failure = self.output(&mut command);
                let diagnostic = String::from_utf8_lossy(&failure.stderr);
                assert!(
                    !failure.status.success() && diagnostic.contains("built without LTO support"),
                    "{linker}: {diagnostic}"
                );
            } else {
                self.run(&mut command);
                self.hello(&lto);
            }
        }
    }

    fn macho(&self) {
        let fixture =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../bald/tests/fixtures/macho-arm64-negative-addend.o");
        for linker in ["bald", "bald-macho"] {
            let alias = self.alias(&format!("m-{linker}"), linker, "ld64.lld");
            let output = format!("{linker}.dylib");
            for binary in [self.bin.join(linker), alias] {
                self.run(
                    self.command(binary)
                        .args(["-dylib", "-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"])
                        .arg(&fixture)
                        .args(["-o", &output]),
                );
                self.magic(&output, b"\xcf\xfa\xed\xfe");
                fs::remove_file(self.local(&output)).unwrap();
            }
        }
    }

    fn pe(&self) {
        fs::write(self.local("start.s"), ".globl mainCRTStartup\nmainCRTStartup:\n mov $42, %eax\n ret\n").unwrap();
        self.run(self.command("x86_64-w64-mingw32-as").args(["start.s", "-o", "start.obj"]));
        for linker in ["bald", "bald-pe"] {
            let gnu = format!("gnu-{linker}.exe");
            self.run(self.command(self.bin.join(linker)).args([
                "-m",
                "i386pep",
                "--entry=mainCRTStartup",
                "--subsystem=console",
                "start.obj",
                "-o",
                &gnu,
            ]));
            self.magic(&gnu, b"MZ");
            let alias = self.alias(&format!("p-{linker}"), linker, "lld-link");
            let msvc = format!("msvc-{linker}.exe");
            self.run(self.command(alias).args([
                &format!("/out:{msvc}"),
                "/entry:mainCRTStartup",
                "/subsystem:console",
                "start.obj",
            ]));
            self.magic(&msvc, b"MZ");
        }
    }

    fn wasm(&self) {
        // A relocatable Wasm object exporting f() = 42, without a compiler dependency.
        fs::write(
            self.local("f.o"),
            b"\0asm\x01\0\0\0\x01\x05\x01\x60\0\x01\x7f\x03\x02\x01\0\n\x06\x01\x04\0\x41\x2a\x0b\0\x11\x07linking\x02\x08\x06\x01\0\0\0\x01f",
        )
        .unwrap();
        let alias = self.alias("wasm-ld", "bald-wasm", "wasm-ld");
        let mut modules = Vec::new();
        for (directory, program) in
            [("bald-wasm", self.bin.join("bald-wasm")), ("bald", self.bin.join("bald")), ("wasm-ld", alias)]
        {
            fs::create_dir_all(self.local(directory)).unwrap();
            // Keep the filename the same because it appears in the Wasm name section.
            let module = format!("{directory}/f.wasm");
            self.run(self.command(program).args(["--no-entry", "--export=f", "f.o", "-o", &module]));
            self.magic(&module, b"\0asm");
            modules.push(fs::read(self.local(&module)).unwrap());
        }
        assert_eq!(modules[0], modules[1], "universal Wasm output");
        assert_eq!(modules[0], modules[2], "aliased Wasm output");
    }

    fn llvm_lto(&self) {
        fn linker_path(option: &str, linker: PathBuf) -> OsString {
            let mut value = OsString::from(option);
            value.push(linker);
            value
        }

        fs::write(self.local("f.c"), "int f(int x) { return x * 6; }\n").unwrap();
        for linker in ["bald", "bald-elf"] {
            for mode in ["-flto", "-flto=thin"] {
                let output = format!("clang-{linker}");
                self.run(
                    self.command("clang")
                        .arg(mode)
                        .arg(linker_path("--ld-path=", self.bin.join(linker)))
                        .args(["hello.c", "-o", &output]),
                );
                self.hello(&output);
            }
        }
        // The Wasm clang driver accepts the linker path via -fuse-ld.
        self.run(
            self.command("clang")
                .args(["--target=wasm32", "-flto", "-O2", "-nostdlib", "-Wl,--no-entry", "-Wl,--export-all"])
                .arg(linker_path("-fuse-ld=", self.bin.join("bald-wasm")))
                .args(["f.c", "-o", "f-lto.wasm"]),
        );
        self.magic("f-lto.wasm", b"\0asm");
        for linker in ["bald", "bald-macho"] {
            let output = format!("f-{linker}.dylib");
            self.run(
                self.command("clang")
                    .args(["-target", "arm64-apple-macos11", "-flto", "-shared", "-nostdlib", "-fuse-ld=lld"])
                    .arg(linker_path("--ld-path=", self.bin.join(linker)))
                    .args(["f.c", "-o", &output]),
            );
            self.magic(&output, b"\xcf\xfa\xed\xfe");
        }
        for linker in ["bald", "bald-pe"] {
            let output = format!("f-{linker}.exe");
            self.run(
                self.command("clang")
                    .args(["--target=x86_64-w64-mingw32", "-flto", "-nostdlib", "-fuse-ld=lld", "-Wl,--entry=f"])
                    .arg(linker_path("--ld-path=", self.bin.join(linker)))
                    .args(["f.c", "-o", &output]),
            );
            self.magic(&output, b"MZ");
        }
        let cache = self.local("cache/bald/lto");
        assert!(!cache.join("built").exists(), "LTO built a helper on demand");
        assert!(
            fs::read_dir(&cache)
                .unwrap_or_else(|error| panic!("embedded LTO helper cache {}: {error}", cache.display()))
                .any(|entry| entry.unwrap().file_type().unwrap().is_dir()),
            "no embedded LTO helper was extracted",
        );
    }
}

#[test]
#[ignore = "requires installed Bald linkers, GCC, binutils and MinGW binutils"]
fn source_installed_linkers_work_outside_the_checkout() {
    let install = Install::new();
    install.help_and_version();
    install.elf();
    install.macho();
    install.pe();
    install.wasm();
    if install.lto == Lto::Llvm {
        install.llvm_lto();
    }
}
