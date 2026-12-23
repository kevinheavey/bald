use bald_par::Once;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use tempfile::{TempDir, tempfile};

#[derive(Debug)]
pub(crate) struct Step<'a> {
    prefix: &'a [&'a str],
    args: &'a [&'a str],
    env: &'static [(&'static str, &'static str)],
    glob: &'static [usize],
    status: Expected,
    input: Option<&'static str>,
    stdout: Option<(&'static str, bool)>,
    stderr: Option<&'static str>,
    merge: bool,
}

#[derive(Debug)]
enum Expected {
    Success,
    Failure,
    Crash,
}

pub(crate) fn cmd<'a>(args: &'a [&'a str]) -> Step<'a> {
    prefixed(&[], args)
}

fn prefixed<'a>(prefix: &'a [&'a str], args: &'a [&'a str]) -> Step<'a> {
    Step {
        prefix,
        args,
        env: &[],
        glob: &[],
        status: Expected::Success,
        input: None,
        stdout: None,
        stderr: None,
        merge: false,
    }
}

impl Step<'_> {
    pub(crate) fn env(mut self, env: &'static [(&'static str, &'static str)]) -> Self {
        self.env = env;
        self
    }

    pub(crate) fn glob(mut self, args: &'static [usize]) -> Self {
        self.glob = args;
        self
    }

    pub(crate) fn fails(mut self) -> Self {
        self.status = Expected::Failure;
        self
    }

    pub(crate) fn crashes(mut self) -> Self {
        self.status = Expected::Crash;
        self
    }

    pub(crate) fn input(mut self, path: &'static str) -> Self {
        self.input = Some(path);
        self
    }

    pub(crate) fn output(mut self, path: &'static str) -> Self {
        self.stdout = Some((path, false));
        self
    }

    pub(crate) fn append(mut self, path: &'static str) -> Self {
        self.stdout = Some((path, true));
        self
    }

    pub(crate) fn error(mut self, path: &'static str) -> Self {
        self.stderr = Some(path);
        self
    }

    pub(crate) fn merge(mut self) -> Self {
        self.merge = true;
        self
    }
}

struct Tools {
    /// PATH for the tools and the linker.
    path: OsString,
    targets: Option<String>,
    gnu_tar: bool,
    non_root: bool,
    python: String,
}

/// PATH, with the tools of the LLVM that `BALD_TEST_NEWER_LLVM` names first:
/// the fixtures need LLVM 23, which need not be the host's default.
fn search_path() -> OsString {
    let path = env::var_os("PATH").unwrap_or_default();
    let newer = env::var_os("BALD_TEST_NEWER_LLVM").map(|root| PathBuf::from(root).join("bin"));
    env::join_paths(newer.into_iter().chain(env::split_paths(&path))).unwrap()
}

fn output_on(path: &OsStr, name: &str, args: &[&str]) -> Option<String> {
    let output = Command::new(name).args(args).env("PATH", path).output().ok()?;
    output.status.success().then(|| String::from_utf8_lossy(&output.stdout).into_owned())
}

fn tool_output(name: &str, args: &[&str]) -> Option<String> {
    output_on(&tools().path, name, args)
}

fn tools() -> &'static Tools {
    static TOOLS: Once<Tools> = Once::new();
    TOOLS.get_or_init(|| {
        let path = search_path();
        let tool_output = |name: &str, args: &[&str]| output_on(&path, name, args);
        Tools {
            targets: tool_output("llvm-config", &["--version"])
                .filter(|version| version.starts_with("23."))
                .and_then(|_| tool_output("llvm-config", &["--targets-built"])),
            gnu_tar: tool_output("tar", &["--version"]).is_some_and(|report| report.contains("GNU tar")),
            python: tool_output(
                if cfg!(windows) { "python" } else { "python3" },
                &["-c", "import sys; print(sys.executable)"],
            )
            .map(|exe| exe.trim().replace('\\', "/"))
            .unwrap_or_else(|| "python3".into()),
            non_root: cfg!(windows) || tool_output("id", &["-u"]).is_some_and(|id| id.trim() != "0"),
            path,
        }
    })
}

fn feature(name: &str, targets: &str) -> bool {
    let target = match name {
        "aarch64" => "AArch64",
        "arm" => "ARM",
        "x86" => "X86",
        "gnutar" => return tools().gnu_tar,
        "clang" => return tool_output("clang", &["--version"]).is_some_and(|version| version.contains("version 23.")),
        "non-root-user" => return tools().non_root,
        "system-windows" => return cfg!(windows),
        "system-netbsd" => return cfg!(target_os = "netbsd"),
        // These describe the linker build, so the invocation must explicitly
        // opt in when exercising a build with these features.
        "diasdk" | "libxml2" | "manifest_tool" => {
            return env::var("BALD_PE_LLD_FEATURES").is_ok_and(|value| value.split(',').any(|flag| flag == name));
        }
        _ => panic!("unknown LLD feature {name}"),
    };
    targets.split_whitespace().any(|item| item == target)
}

pub(crate) struct Case {
    source: PathBuf,
    fixtures: PathBuf,
    coff: bool,
    scratch: TempDir,
    cwd: PathBuf,
    temporary: PathBuf,
    deadline: Instant,
    reference: Option<PathBuf>,
    stages: usize,
}

impl Case {
    pub(crate) fn start(source: &str, requires: &[&str], unsupported: &[&str]) -> Option<Self> {
        let Some(targets) = tools().targets.as_deref() else {
            assert!(
                env::var_os("BALD_REQUIRE_PE_LLD").is_none(),
                "LLVM 23 tools (including llvm-config) must be on PATH or in BALD_TEST_NEWER_LLVM"
            );
            eprintln!("skipping: {source}: LLVM 23 tools are required");
            return None;
        };
        if let Some(missing) = requires.iter().find(|name| !feature(name, targets)) {
            eprintln!("skipping: {source}: requires {missing}");
            return None;
        }
        if let Some(present) = unsupported.iter().find(|name| feature(name, targets)) {
            eprintln!("skipping: {source}: unsupported with {present}");
            return None;
        }
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/pe_upstream/lld/fixtures");
        let coff = source.starts_with("COFF/");
        let source = fixtures.join("lld/test").join(source);
        assert!(source.is_file(), "missing LLVM fixture {}", source.display());
        let scratch = tempfile::Builder::new().prefix("bald-pe-lld-").tempdir().unwrap();
        let cwd = scratch.path().canonicalize().unwrap();
        // Windows canonical paths have a verbatim prefix that COFF option
        // parsing and archive filename normalization do not expect.
        let cwd = PathBuf::from(cwd.to_string_lossy().trim_start_matches(r"\\?\"));
        let temporary = cwd.join(format!("{}.tmp", source.file_name().unwrap().to_string_lossy()));
        Some(Self {
            source,
            fixtures,
            coff,
            scratch,
            cwd,
            temporary,
            deadline: Instant::now() + Duration::from_secs(180),
            reference: env::var_os("BALD_PE_LLD_REFERENCE").map(|path| std::path::absolute(path).unwrap()),
            stages: 0,
        })
    }

    fn expand(&self, arg: &str) -> String {
        let source_dir = self.source.parent().unwrap();
        let temp = self.temporary.to_string_lossy().replace('\\', "/");
        let dir = source_dir.to_string_lossy().replace('\\', "/");
        let llvm = self.fixtures.join("llvm");
        let basename = self.source.file_name().unwrap().to_string_lossy();
        let substitute = [
            ("%llvm_src_root", llvm.to_string_lossy().replace('\\', "/")),
            ("%basename_t", basename.into_owned()),
            ("%errc_ENOENT", "No such file or directory".into()),
            ("%errc_EACCES", "Permission denied".into()),
            ("%:t", colon_path(&temp)),
            ("%:p", colon_path(&dir)),
            ("%python", tools().python.clone()),
            ("%/t", temp.clone()),
            ("%s", self.source.to_string_lossy().replace('\\', "/")),
            ("%p", dir.clone()),
            ("%S", dir),
            ("%T", self.scratch.path().to_string_lossy().replace('\\', "/")),
            ("%t", temp),
            ("%%", "%".into()),
        ];

        // Expand only the original argument. A substituted path can itself
        // contain a percent sign or a space.
        let mut value = String::new();
        let mut rest = arg;
        while let Some(start) = rest.find('%') {
            value.push_str(&rest[..start]);
            rest = &rest[start..];
            if let Some((key, replacement)) = substitute.iter().find(|(key, _)| rest.starts_with(key)) {
                value.push_str(replacement);
                rest = &rest[key.len()..];
            } else {
                value.push('%');
                rest = &rest[1..];
            }
        }
        value.push_str(rest);
        value
    }

    pub(crate) fn cd(&mut self, path: &str) {
        let dir = self.cwd.join(self.expand(path));
        assert!(dir.is_dir(), "cd: no directory {}", dir.display());
        self.cwd = dir;
    }

    pub(crate) fn read(&self, path: &str) -> Vec<u8> {
        fs::read(self.path(path)).unwrap_or_else(|error| panic!("reading {path}: {error}"))
    }

    pub(crate) fn path(&self, path: &str) -> PathBuf {
        self.cwd.join(self.expand(path))
    }

    fn args(&self, step: &Step<'_>) -> Vec<String> {
        let mut args = Vec::with_capacity(step.prefix.len() + step.args.len());
        for (index, arg) in step.prefix.iter().chain(step.args).enumerate() {
            let value = self.expand(arg);
            if step.glob.contains(&index) {
                args.extend(expand_glob(&self.cwd, value));
            } else {
                args.push(value);
            }
        }
        args
    }

    fn linker(&self, name: &str) -> PathBuf {
        let from = self.reference.as_ref().map_or_else(
            || PathBuf::from(env!("CARGO_BIN_EXE_bald")),
            |dir| dir.join(format!("{name}{}", env::consts::EXE_SUFFIX)),
        );
        let path = self.scratch.path().join(format!("{name}{}", env::consts::EXE_SUFFIX));
        if !path.exists() {
            #[cfg(unix)]
            std::os::unix::fs::symlink(&from, &path).unwrap();
            #[cfg(not(unix))]
            fs::copy(&from, &path).unwrap();
        }
        path
    }

    fn command(&self, args: &mut [String]) -> Command {
        let executable = match args[0].as_str() {
            "lld-link" | "LLD-LINK" => self.linker(&args[0]),
            "ld.lld" => self.linker("ld.lld"),
            "./lld-link" if cfg!(windows) => self.cwd.join("lld-link.exe"),
            "cp" if args[1] == "lld-link" => {
                args[1] = self.linker("lld-link").to_string_lossy().into_owned();
                args[2].push_str(env::consts::EXE_SUFFIX);
                PathBuf::from("cp")
            }
            executable => PathBuf::from(executable),
        };
        let mut command = Command::new(executable);
        command
            .args(&args[1..])
            .current_dir(&self.cwd)
            .env("PATH", &tools().path)
            .env("LC_ALL", "C")
            .env("PYTHONDONTWRITEBYTECODE", "1")
            .env("LLD_VERSION", "LLD 1.0")
            .env("LLD_IN_TEST", if self.coff { "2" } else { "1" })
            .env("BALD_CACHE", "0")
            .env("BALD_THREADS", "1")
            .env("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0")
            .env_remove("LINK")
            .env_remove("_LINK_")
            .env_remove("LIB")
            .env_remove("LLD_REPRODUCE")
            .env_remove("SOURCE_DATE_EPOCH");
        command
    }

    // Common RUN forms emitted by port-pe-lld-tests.py. Keep the original
    // argument order, expansions, and stage numbers in the same pipeline.
    pub(crate) fn exec(&mut self, args: &[&str]) {
        self.run(&[cmd(args)]);
    }

    pub(crate) fn assemble(&mut self, triple: &str, source: &str, object: &str) {
        self.exec(&["llvm-mc", "-filetype=obj", triple, source, "-o", object]);
    }

    pub(crate) fn mc_x64(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["llvm-mc", "-triple", "x86_64-windows-msvc"], args)]);
    }

    pub(crate) fn mc(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["llvm-mc"], args)]);
    }

    pub(crate) fn link_main(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "/out:%t.exe", "/entry:main"], args)]);
    }

    pub(crate) fn arm64x_load_config(&mut self, output: &str, args: &[&str]) {
        self.run(&[prefixed(
            &[
                "lld-link",
                "-machine:arm64x",
                "-dll",
                "-noentry",
                output,
                "loadconfig-arm64.obj",
                "loadconfig-arm64ec.obj",
            ],
            args,
        )]);
    }

    pub(crate) fn arm64ec_load_config(&mut self, output: &str, args: &[&str]) {
        self.run(&[prefixed(
            &["lld-link", "-machine:arm64ec", "-dll", "-noentry", output, "loadconfig-arm64ec.obj"],
            args,
        )]);
    }

    pub(crate) fn arm64ec_dll_noentry(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-machine:arm64ec", "-dll", "-noentry"], args)]);
    }

    pub(crate) fn arm64x_dll_noentry(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-machine:arm64x", "-dll", "-noentry"], args)]);
    }

    pub(crate) fn arm64ec_dll(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-machine:arm64ec", "-dll"], args)]);
    }

    pub(crate) fn arm64x_dll(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-machine:arm64x", "-dll"], args)]);
    }

    pub(crate) fn dll_noentry(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-dll", "-noentry"], args)]);
    }

    pub(crate) fn link_lto_cache(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "/lldltocache:%t.cache", "/entry:main", "/out:%t3", "%t2.o"], args)]);
    }

    pub(crate) fn link_mingw_main(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "/lldmingw", "/out:%t.exe", "/entry:main"], args)]);
    }

    pub(crate) fn link_mingw(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link", "-lldmingw"], args)]);
    }

    pub(crate) fn link(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link"], args)]);
    }

    /// Pipe the tool output to FileCheck with the original check arguments.
    pub(crate) fn check_step(&mut self, step: Step<'_>, checks: &[&str]) {
        self.run(&[step, prefixed(&["FileCheck"], checks)]);
    }

    pub(crate) fn check(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(cmd(args), checks);
    }

    pub(crate) fn link_log(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link"], args).output("%t.log").merge()]);
    }

    pub(crate) fn reject_link_log(&mut self, args: &[&str]) {
        self.run(&[prefixed(&["lld-link"], args).fails().output("%t.log").merge()]);
    }

    pub(crate) fn check_link_stdout(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["lld-link"], args), checks);
    }

    pub(crate) fn check_link_in_test(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["lld-link"], args).env(&[("LLD_IN_TEST", "1")]).merge(), checks);
    }

    pub(crate) fn reject_link_in_test(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["lld-link"], args).fails().env(&[("LLD_IN_TEST", "1")]).merge(), checks);
    }

    pub(crate) fn check_link(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["lld-link"], args).merge(), checks);
    }

    pub(crate) fn reject_link(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["lld-link"], args).fails().merge(), checks);
    }

    pub(crate) fn trace_x64_input_first(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["ld.lld", "-###", "foo.o", "-m", "i386pep"], args).merge(), checks);
    }

    pub(crate) fn trace_x64_target_first(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["ld.lld", "-###", "-m", "i386pep", "foo.o"], args).merge(), checks);
    }

    pub(crate) fn trace_x86_target_first(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["ld.lld", "-###", "-m", "i386pe", "foo.o"], args).merge(), checks);
    }

    pub(crate) fn driver_trace(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["ld.lld", "-###"], args).merge(), checks);
    }

    pub(crate) fn readobj(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["llvm-readobj"], args), checks);
    }

    pub(crate) fn objdump(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["llvm-objdump"], args), checks);
    }

    pub(crate) fn pdbutil(&mut self, args: &[&str], checks: &[&str]) {
        self.check_step(prefixed(&["llvm-pdbutil"], args), checks);
    }

    pub(crate) fn run(&mut self, pipeline: &[Step<'_>]) {
        self.run_pipeline(pipeline, false);
    }

    pub(crate) fn allow_failure(&mut self, pipeline: &[Step<'_>]) {
        self.run_pipeline(pipeline, true);
    }

    fn run_pipeline(&mut self, pipeline: &[Step<'_>], allow_failure: bool) {
        let mut input = None;
        let mut failures = Vec::new();
        let mut trace = Vec::new();
        for step in pipeline {
            self.stages += 1;
            let mut args = self.args(step);
            let mut command = self.command(&mut args);
            for (key, value) in step.env {
                command.env(key, self.expand(value));
            }
            if let Some(path) = step.input {
                input = Some(File::open(self.cwd.join(self.expand(path))).unwrap());
            }
            command.stdin(input.take().map_or_else(Stdio::null, Stdio::from));

            // Spool each pipeline stage so binary streams remain byte-exact,
            // stderr can share stdout's descriptor, and no readers can deadlock.
            let mut stdout = tempfile().unwrap();
            let mut stderr = tempfile().unwrap();
            let out = match step.stdout {
                Some((path, append)) => self.redirect(path, append),
                None => stdout.try_clone().unwrap(),
            };
            let err = if step.merge {
                out.try_clone().unwrap()
            } else if let Some(path) = step.stderr {
                self.redirect(path, false)
            } else {
                stderr.try_clone().unwrap()
            };
            command.stdout(out).stderr(err);
            let status = wait(&mut command, self.deadline);
            let expected = match step.status {
                Expected::Success => status.success(),
                Expected::Failure => status.code().is_some_and(|code| {
                    let bald_link = self.reference.is_none()
                        && matches!(args[0].as_str(), "lld-link" | "LLD-LINK" | "./lld-link" | "ld.lld");
                    code > 0 && !(bald_link && code == 101)
                }),
                Expected::Crash => status.code().is_none_or(|code| code < 0),
            };
            if !expected {
                failures.push(format!("step {}: expected {:?}, got {status}", self.stages, step.status));
            }
            trace.push(format!("{args:?}\n{}{}", preview(&mut stdout), preview(&mut stderr)));
            stdout.rewind().unwrap();
            input = Some(stdout);
        }
        assert!(
            failures.is_empty() || allow_failure,
            "{}\n{}\n{}",
            self.source.display(),
            failures.join("\n"),
            trace.join("\n")
        );
    }

    fn redirect(&self, path: &str, append: bool) -> File {
        if path == "/dev/null" {
            return tempfile().unwrap();
        }
        let path = self.cwd.join(self.expand(path));
        OpenOptions::new()
            .create(true)
            .write(true)
            .append(append)
            .truncate(!append)
            .open(&path)
            .unwrap_or_else(|err| panic!("redirect {}: {err}", path.display()))
    }
}

fn colon_path(path: &str) -> String {
    if cfg!(windows) { path.replacen(':', "", 1) } else { path.trim_start_matches('/').into() }
}

fn expand_glob(cwd: &Path, arg: String) -> Vec<String> {
    // The imported cases only use wildcards in the final path component.
    let path = Path::new(&arg);
    let dir = path.parent().unwrap();
    let pattern = path.file_name().unwrap().to_string_lossy();
    let pattern = regex_lite::escape(&pattern).replace(r"\*", ".*").replace(r"\?", ".");
    let pattern = regex_lite::Regex::new(&format!("^{pattern}$")).unwrap();
    let mut matches: Vec<_> = fs::read_dir(cwd.join(dir))
        .into_iter()
        .flatten()
        .map(|entry| entry.unwrap().file_name())
        .filter(|name| pattern.is_match(&name.to_string_lossy()))
        .map(|name| dir.join(name).to_string_lossy().into_owned())
        .collect();
    if matches.is_empty() {
        matches.push(arg);
    }
    matches.sort();
    matches
}

fn preview(file: &mut File) -> String {
    file.rewind().unwrap();
    let mut data = Vec::new();
    file.take(8192).read_to_end(&mut data).unwrap();
    String::from_utf8_lossy(&data).into_owned()
}

fn wait(command: &mut Command, deadline: Instant) -> ExitStatus {
    let mut child = command.spawn().unwrap_or_else(|err| panic!("could not start {command:?}: {err}"));
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("time limit exceeded running {command:?}");
        }
        thread::sleep(Duration::from_millis(5));
    }
}
