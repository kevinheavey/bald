use bald_par::Once;
use bald_test_support_base::{bald_bfd_executable, stage_bfd_linker};
use regex_lite::Regex;
use std::collections::HashSet;
use std::fs;
use std::os::unix::fs::symlink;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/elf_binutils_lto/fixtures");

pub(crate) struct Step {
    pub(crate) label: &'static str,
    pub(crate) dependencies: &'static [&'static Step],
    pub(crate) recipe: fn(&Case, bool),
}

impl Step {
    pub(crate) fn run(&self, case: &Case) {
        self.prepare(case, &mut HashSet::new(), true);
    }

    fn prepare(&self, case: &Case, prepared: &mut HashSet<&'static str>, check: bool) {
        if prepared.insert(self.label) {
            for dep in self.dependencies {
                dep.prepare(case, prepared, false);
            }
            (self.recipe)(case, check);
        }
    }
}

pub(crate) struct Case {
    dir: tempfile::TempDir,
    label: &'static str,
    plugin: &'static Path,
}

pub(crate) struct Linked<'a> {
    case: &'a Case,
    target: &'a str,
}

impl Linked<'_> {
    // Dependencies must still link, but only the selected case checks its output.
    pub(crate) fn run_if(self, check: bool, expected: &str) {
        if check {
            self.case.run(self.target, expected);
        }
    }

    pub(crate) fn compare_dynsyms(&self, check: bool, files: &[&str]) {
        for file in files {
            self.compare_if(check, "readelf", "--dyn-syms --wide", file);
        }
    }

    pub(crate) fn compare_if(&self, check: bool, program: &str, flags: &str, expected: &str) {
        if check {
            self.case.compare(expected, &self.case.dump(program, flags, self.target));
        }
    }
}

impl Case {
    pub(crate) fn new(label: &'static str) -> Option<Self> {
        static GCC_PLUGIN: Once<Option<PathBuf>> = Once::new();
        let plugin = GCC_PLUGIN.get_or_init(gcc_plugin);
        let Some(plugin) = plugin.as_deref() else {
            eprintln!("skipping {label}: native GCC, G++ and liblto_plugin.so are required");
            return None;
        };
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("tmpdir")).unwrap();
        fs::create_dir(dir.path().join("bin")).unwrap();
        stage_bfd_linker(bald_bfd_executable(), dir.path().join("bin/ld")).unwrap();
        for entry in fs::read_dir(FIXTURES).unwrap() {
            let path = entry.unwrap().path();
            if matches!(path.extension().and_then(|ext| ext.to_str()), Some("t" | "ver")) {
                symlink(&path, dir.path().join(path.file_name().unwrap())).unwrap();
            }
        }
        Some(Self { dir, label, plugin })
    }

    fn plugin_args(&self, command: &mut Command, flags: &str) {
        for flag in flags.split_whitespace() {
            if flag.contains("PLUGIN") {
                command.arg(flag.replace("PLUGIN", self.plugin.to_str().unwrap()));
            } else {
                command.arg(flag);
            }
        }
    }

    pub(crate) fn command(&self, program: &str, args: &str) -> Command {
        let mut command = Command::new(binutils_tool(program));
        command.current_dir(self.dir.path()).env("LC_ALL", "C").env("BALD_CACHE", "0");
        self.plugin_args(&mut command, args);
        command
    }

    pub(crate) fn output(&self, command: &mut Command) -> Output {
        command.output().unwrap_or_else(|error| panic!("{}: {command:?}: {error}", self.label))
    }

    pub(crate) fn status(&self, command: &Command, output: &Output, success: bool) {
        assert!(
            output.status.code().is_some() && output.status.success() == success,
            "{}: {command:?} returned {}\n{}",
            self.label,
            output.status,
            messages(output),
        );
    }

    pub(crate) fn ok(&self, command: &mut Command) -> Output {
        let output = self.output(command);
        self.status(command, &output, true);
        output
    }

    pub(crate) fn compile(&self, driver: &str, flags: &str, files: &str) -> Vec<PathBuf> {
        files
            .split_whitespace()
            .map(|file| {
                let input = Path::new(FIXTURES).join(file);
                let object = Path::new("tmpdir").join(Path::new(file).with_extension("o"));
                self.ok(self
                    .command(driver, "-c -fno-lto")
                    // The upstream C fixtures include pre-C23 declarations.
                    .args((driver == "gcc" && file.ends_with(".c")).then_some("-std=gnu17"))
                    .args(flags.split_whitespace())
                    .arg(input)
                    .arg("-o")
                    .arg(&object));
                object
            })
            .collect()
    }

    pub(crate) fn linker(&self, driver: &str, flags: &str, target: &str) -> Command {
        let mut command = self.command(driver, "");
        command.arg(format!("-B{}/bin/", self.dir.path().display()));
        command.args(["-o", target, "-Ltmpdir"]);
        self.plugin_args(&mut command, flags);
        command
    }

    pub(crate) fn link(
        &self,
        driver: &str,
        compile_flags: &str,
        sources: &str,
        link_flags: &str,
        target: &str,
        after: &str,
    ) -> (Command, Output) {
        let objects = self.compile(driver, compile_flags, sources);
        let mut command = self.linker(driver, link_flags, target);
        command.args(objects).args(after.split_whitespace());
        let output = self.output(&mut command);
        (command, output)
    }

    pub(crate) fn link_ok<'a>(
        &'a self,
        driver: &str,
        compile_flags: &str,
        sources: &str,
        link_flags: &str,
        target: &'a str,
        after: &str,
    ) -> Linked<'a> {
        let (command, output) = self.link(driver, compile_flags, sources, link_flags, target, after);
        self.status(&command, &output, true);
        Linked { case: self, target }
    }

    pub(crate) fn gcc_link<'a>(&'a self, compile: &str, sources: &str, link: &str, target: &'a str) -> Linked<'a> {
        self.link_ok("gcc", compile, sources, link, target, "")
    }

    pub(crate) fn gxx_link<'a>(&'a self, compile: &str, sources: &str, link: &str, target: &'a str) -> Linked<'a> {
        self.link_ok("g++", compile, sources, link, target, "")
    }

    pub(crate) fn gcc_archive(&self, compile: &str, sources: &str, flags: &str, target: &str) {
        let objects = self.compile("gcc", compile, sources);
        self.archive(flags, target, &objects);
    }

    /// Let the compiler driver supply its startup files for already-built objects.
    pub(crate) fn link_objects<'a>(&'a self, driver: &str, flags: &str, target: &'a str) -> Linked<'a> {
        self.link_ok(driver, "", "dummy.c", flags, target, "")
    }

    pub(crate) fn relocatable<'a>(&'a self, flags: &str, target: &'a str) -> Linked<'a> {
        let objects = self.compile("gcc", "", "dummy.s");
        let mut command = self.command(bald_bfd_executable().to_str().unwrap(), flags);
        self.ok(command.args(["-o", target]).args(objects));
        Linked { case: self, target }
    }

    pub(crate) fn archive(&self, flags: &str, target: &str, objects: &[PathBuf]) {
        let mut command = self.command("ar", "rc");
        self.plugin_args(&mut command, flags);
        self.ok(command.arg(target).args(objects));
    }

    pub(crate) fn dump(&self, program: &str, flags: &str, target: &str) -> String {
        let output = self.ok(self.command(program, flags).arg(target));
        String::from_utf8(output.stdout).expect("binutils dump is text")
    }

    pub(crate) fn run(&self, target: &str, expected: &str) {
        let output = self.ok(&mut self.command(target, ""));
        self.compare(expected, &String::from_utf8_lossy(&output.stdout));
    }

    pub(crate) fn pattern(&self, regex: &str, text: &str) {
        assert!(Regex::new(regex).unwrap().is_match(text), "{}: missing /{regex}/ in:\n{text}", self.label);
    }

    // The selected upstream files use line expressions, #... to skip
    // intervening lines, #pass to allow trailing lines and #failif to
    // invert a pattern match. Other # lines are dump options or comments.
    pub(crate) fn compare(&self, file: &str, text: &str) {
        let expected = fs::read_to_string(Path::new(FIXTURES).join(file)).unwrap();
        let mut actual = text.lines().filter(|line| !line.trim().is_empty());
        let mut skip = false;
        let mut matched = true;
        let mut allow_trailing = false;
        for line in expected.lines().filter(|line| !line.trim().is_empty()) {
            match line {
                "#..." => skip = true,
                "#pass" => {
                    allow_trailing = true;
                    break;
                }
                _ if line.starts_with('#') => {}
                _ => {
                    let expression = Regex::new(&format!("^(?:{line})$")).unwrap();
                    matched = if skip {
                        actual.any(|line| expression.is_match(line))
                    } else {
                        actual.next().is_some_and(|line| expression.is_match(line))
                    };
                    if !matched {
                        break;
                    }
                    skip = false;
                }
            }
        }
        matched &= skip || allow_trailing || actual.next().is_none();
        let forbidden = expected.lines().any(|line| line == "#failif");
        assert_ne!(matched, forbidden, "{}: {file} did not match expectation:\n{text}", self.label);
    }
}

fn gcc_plugin() -> Option<PathBuf> {
    Command::new("g++").arg("--version").output().ok()?.status.success().then_some(())?;
    let output = Command::new("gcc").arg("-print-file-name=liblto_plugin.so").output().ok()?;
    if !output.status.success() {
        return None;
    }
    let file = PathBuf::from(std::str::from_utf8(&output.stdout).ok()?.trim());
    file.is_absolute().then_some(())?;
    file.is_file().then_some(file)
}

pub(crate) fn messages(output: &Output) -> String {
    String::from_utf8_lossy(&[output.stdout.as_slice(), output.stderr.as_slice()].concat()).into_owned()
}

pub(crate) fn low_fd_limit(command: &mut Command) {
    // SAFETY: setrlimit is async-signal-safe and only changes the child.
    unsafe {
        command.pre_exec(|| {
            let limit = libc::rlimit { rlim_cur: 20, rlim_max: 20 };
            if libc::setrlimit(libc::RLIMIT_NOFILE, &limit) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
}

/// The upstream cases expect binutils 2.44's tools: its `nm` reads a mixed
/// relocatable's `.gnu_object_only` section, which older ones ignore. Use the
/// reference installation's when it has the tool (`BALD_REFERENCE_GNU_LD`, as
/// the other GNU-reference tests locate it), else the one on the PATH.
fn binutils_tool(program: &str) -> std::ffi::OsString {
    const TOOLS: [&str; 6] = ["nm", "objdump", "ar", "readelf", "objcopy", "strip"];
    let reference = std::env::var_os("BALD_REFERENCE_GNU_LD")
        .map_or_else(|| PathBuf::from("/opt/bald-test/binutils-2.44/bin/ld"), PathBuf::from);
    let candidate = reference.with_file_name(program);
    if TOOLS.contains(&program) && candidate.is_file() { candidate.into_os_string() } else { program.into() }
}
