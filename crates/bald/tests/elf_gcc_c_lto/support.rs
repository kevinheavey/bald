use bald_par::Once;
use bald_test_support_base::{bald_bfd_executable, stage_bfd_linker};
use bald_test_support_drivers::output_with_timeout;
use regex_lite::Regex;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::Duration;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/elf_gcc_c_lto/fixtures/gcc.dg/lto");
const LTO_OPTIONS: &[&str] = &[
    "-O0 -flto -flto-partition=none -fuse-linker-plugin",
    "-O2 -flto -flto-partition=none -fuse-linker-plugin -fno-fat-lto-objects",
    "-O0 -flto -flto-partition=1to1 -fno-use-linker-plugin",
    "-O2 -flto -flto-partition=1to1 -fno-use-linker-plugin",
    "-O0 -flto -fuse-linker-plugin -fno-fat-lto-objects",
    "-O2 -flto -fuse-linker-plugin",
];

#[derive(Clone, Copy)]
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(crate) enum Action {
    Assemble,
    Link,
    Run,
    ArchiveLink,
    IncrementalLink,
}

#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(crate) enum Artifact {
    Symbols,
    Assembly,
    Wpa(&'static str),
    Ltrans(&'static str),
}

pub(crate) struct Scan(pub Artifact, pub &'static str, pub Option<usize>);

pub(crate) struct Diagnostic(pub &'static str, pub u32, pub &'static str, pub &'static str);

pub(crate) struct Case {
    pub name: &'static str,
    pub action: Action,
    pub sources: usize,
    pub variants: &'static [&'static str],
    pub source_flags: &'static [(usize, &'static str)],
    pub additional_flags: &'static str,
    pub link_flags: &'static str,
    pub suppress_link_flags: &'static str,
    pub scans: &'static [Scan],
    pub diagnostics: &'static [Diagnostic],
    pub min_gcc: u32,
    pub timeout: Duration,
    pub probe: Option<(&'static str, &'static str)>,
}

pub(crate) const DEFAULT_CASE: Case = Case {
    name: "",
    action: Action::Link,
    sources: 1,
    variants: LTO_OPTIONS,
    source_flags: &[],
    additional_flags: "",
    link_flags: "",
    suppress_link_flags: "",
    scans: &[],
    diagnostics: &[],
    min_gcc: 14,
    timeout: Duration::from_secs(120),
    probe: None,
};

impl Case {
    pub(crate) fn run(&self) {
        let Some(Compiler { version, .. }) = compiler() else {
            eprintln!("skipping: {}: native GCC with liblto_plugin.so is required", self.name);
            return;
        };
        if *version < self.min_gcc {
            eprintln!("skipping: {}: requires GCC {}, found GCC {version}", self.name, self.min_gcc);
            return;
        }
        if let Some((flags, source)) = self.probe
            && !supports_target(flags, source)
        {
            eprintln!("skipping: {}: GCC or its assembler does not support {flags}", self.name);
            return;
        }
        for flags in self.variants {
            self.run_variant(flags);
        }
    }

    fn run_variant(&self, flags: &str) {
        let work = tempfile::tempdir().expect("GCC LTO test directory");
        let dir = work.path();
        let objects: Vec<_> = (0..self.sources)
            .map(|i| {
                let source = Path::new(FIXTURES).join(format!("{}_{i}.c", self.name));
                let object = format!("input{i}.o");
                let source_flags = self.source_flags.iter().find(|(unit, _)| *unit == i).map_or("", |(_, flags)| flags);
                self.ok(gcc(dir)
                    .arg("-c")
                    .args(words(flags))
                    .args(words(source_flags))
                    .args(words(self.additional_flags))
                    .arg(source)
                    .args(["-o", &object]));
                assert!(dir.join(&object).is_file(), "{}: missing {object}", self.name);
                object
            })
            .collect();
        if matches!(self.action, Action::Assemble) {
            return;
        }

        let bin = dir.join("bin");
        fs::create_dir(&bin).unwrap();
        stage_bfd_linker(bald_bfd_executable(), bin.join("ld")).expect("stage Bald as GCC's linker");
        let linker = || {
            let mut gcc = gcc(dir);
            gcc.arg(format!("-B{}/", bin.display()));
            gcc
        };
        let mut inputs: Vec<_> = objects.iter().map(String::as_str).collect();
        match self.action {
            Action::ArchiveLink => {
                self.ok(command(dir, &format!("gcc-ar{}", suffix())).args(["rcs", "libinputs.a"]).args(&inputs[1..]));
                inputs.splice(1.., ["libinputs.a"]);
            }
            Action::IncrementalLink if words(flags).any(|flag| flag == "-fuse-linker-plugin") => {
                self.ok(linker().args(["-r", "-nostdlib", "-o", "inputs.o"]).args(&inputs[1..]));
                inputs.splice(1.., ["inputs.o"]);
            }
            Action::Assemble | Action::Link | Action::Run | Action::IncrementalLink => {}
        }
        let link_flags = words(flags).filter(|flag| !words(self.suppress_link_flags).any(|skip| skip == *flag));
        let linked = self.ok(linker()
            .args(inputs)
            .args(link_flags)
            .args(words(self.additional_flags))
            .args(words(self.link_flags))
            .args(["-o", "linked"]));
        assert!(dir.join("linked").is_file(), "{}: missing linker output", self.name);

        self.check_diagnostics(flags, &linked);
        for scan in self.scans {
            self.scan(dir, scan);
        }
        if matches!(self.action, Action::Run) {
            self.ok(&mut command(dir, "./linked"));
        }
    }

    fn check_diagnostics(&self, flags: &str, output: &Output) {
        if words(flags).any(|flag| flag == "-fno-use-linker-plugin") {
            return; // These GCC variants may use the native half of a fat object.
        }
        let stderr = String::from_utf8_lossy(&output.stderr);
        for Diagnostic(file, line, kind, pattern) in self.diagnostics {
            let location = format!("{file}:{line}:");
            assert!(
                stderr.lines().any(|text| text.contains(&location) && text.contains(kind) && text.contains(pattern)),
                "{}: missing {kind} at {location} containing {pattern:?} ({flags})\n{stderr}",
                self.name
            );
        }
        // The diagnostic-pragmas cases also check that GCC suppresses the
        // warning at every call site without a dg-lto-warning directive.
        if self.diagnostics.iter().any(|Diagnostic(_, _, _, pattern)| *pattern == "-Wfree-nonheap-object") {
            for warning in
                stderr.lines().filter(|text| text.contains("warning:") && text.ends_with("[-Wfree-nonheap-object]"))
            {
                assert!(
                    self.diagnostics
                        .iter()
                        .any(|Diagnostic(file, line, _, _)| warning.contains(&format!("{file}:{line}:"))),
                    "{}: unexpected warning ({flags})\n{warning}",
                    self.name
                );
            }
        }
    }

    fn scan(&self, dir: &Path, Scan(artifact, pattern, expected): &Scan) {
        let text = match artifact {
            Artifact::Symbols => String::from_utf8(self.ok(command(dir, "nm").arg("linked")).stdout).unwrap(),
            Artifact::Assembly => self.read_artifacts(dir, |name| name.contains(".ltrans") && name.ends_with(".s")),
            Artifact::Wpa(pass) => {
                self.read_artifacts(dir, |name| name.contains(".wpa.") && name.ends_with(&format!(".{pass}")))
            }
            Artifact::Ltrans(pass) => {
                self.read_artifacts(dir, |name| name.contains(".ltrans") && name.ends_with(&format!(".{pass}")))
            }
        };
        let matches = Regex::new(pattern).expect("GCC LTO scan pattern").find_iter(&text).count();
        assert!(
            expected.map_or(matches > 0, |count| matches == count),
            "{}: {pattern:?} matched {matches} times, expected {expected:?}",
            self.name
        );
    }

    fn read_artifacts(&self, dir: &Path, is_match: impl Fn(&str) -> bool) -> String {
        let files: Vec<_> = fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.file_name().and_then(|name| name.to_str()).is_some_and(&is_match))
            .collect();
        assert!(!files.is_empty(), "{}: GCC generated no matching scan artifacts", self.name);
        files.iter().map(|path| fs::read_to_string(path).unwrap()).collect::<Vec<_>>().join("\n")
    }

    fn ok(&self, command: &mut Command) -> Output {
        let (output, timed_out) = output_with_timeout(command, self.timeout);
        assert!(!timed_out, "{}: {command:?} timed out", self.name);
        assert!(
            output.status.success(),
            "{}: {command:?} returned {}\n{}{}",
            self.name,
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }
}

fn supports_target(flags: &str, source: &str) -> bool {
    let dir = tempfile::tempdir().unwrap();
    let mut child = gcc(dir.path())
        .args(words(flags))
        .args(["-x", "c", "-c", "-", "-o", "probe.o"])
        .stdin(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("launch GCC target probe");
    child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
    child.wait().unwrap().success()
}

fn words(flags: &str) -> impl Iterator<Item = &str> {
    flags.split_ascii_whitespace()
}

fn gcc(dir: &Path) -> Command {
    // Preserve the C dialect of fixtures written before GCC defaulted to C23.
    let mut command = command(dir, &format!("gcc{}", suffix()));
    command.arg("-std=gnu17");
    command
}

fn command(dir: &Path, program: &str) -> Command {
    let mut command = Command::new(program);
    command.current_dir(dir).env("LC_ALL", "C").env("BALD_CACHE", "0");
    command
}

/// The compiler the cases use: the newest GCC here, which need not be the
/// host's default. Most cases come from releases newer than Ubuntu 24.04's.
struct Compiler {
    /// What its programs add to their names, such as `-14`.
    suffix: String,
    version: u32,
}

fn compiler() -> &'static Option<Compiler> {
    static COMPILER: Once<Option<Compiler>> = Once::new();
    COMPILER.get_or_init(|| {
        let versioned = (14..=17).rev().map(|major| format!("-{major}"));
        let suffixes = std::iter::once(String::new()).chain(versioned);
        // The plain name wins when it is as new as any.
        let found = suffixes.filter_map(|suffix| Some(Compiler { version: gcc_version(&suffix)?, suffix }));
        found.reduce(|best, next| if next.version > best.version { next } else { best })
    })
}

fn suffix() -> &'static str {
    compiler().as_ref().map_or("", |compiler| &compiler.suffix)
}

fn gcc_version(suffix: &str) -> Option<u32> {
    let gcc = format!("gcc{suffix}");
    let output = match Command::new(&gcc).arg("-print-file-name=liblto_plugin.so").output() {
        Ok(output) => output,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return None,
        Err(error) => panic!("query GCC's LTO plugin: {error}"),
    };
    assert!(output.status.success(), "gcc -print-file-name failed: {output:?}");
    let plugin = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim());
    if !plugin.is_absolute() || !plugin.is_file() {
        return None;
    }
    let version = Command::new(&gcc).arg("-dumpversion").output().expect("query GCC version");
    assert!(version.status.success(), "gcc -dumpversion failed: {version:?}");
    Some(String::from_utf8(version.stdout).unwrap().trim().split('.').next().unwrap().parse().unwrap())
}
