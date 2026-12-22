use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Run `command`, panicking with its stdout and stderr unless it succeeds. A spawn meeting ETXTBSY is
/// retried: a program this process just wrote stays open in children other test threads forked.
#[track_caller]
pub fn output_ok(command: &mut Command, what: &str) -> Output {
    let mut output = command.output();
    for _ in 0..100 {
        if !output.as_ref().is_err_and(|e| e.kind() == std::io::ErrorKind::ExecutableFileBusy) {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
        output = command.output();
    }
    let output = output.unwrap_or_else(|error| panic!("cannot run {what} ({command:?}): {error}"));
    assert!(
        output.status.success(),
        "{what} failed ({command:?}, {}):\n{}{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

/// Can this host assemble (and run) the x86-64 Linux ELF these tests are
/// built from? Callers skip visibly ("skipping:") when it cannot.
pub fn elf_x86_64_host() -> bool {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return false;
    }
    static OK: bald_par::Once<bool> = bald_par::Once::new();
    *OK.get_or_init(|| {
        let Ok(d) = tempfile::tempdir() else {
            return false;
        };
        let s = d.path().join("probe.s");
        if std::fs::write(&s, ".text\n.globl _start\n_start:\n mov $60, %rax\n syscall\n").is_err() {
            return false;
        }
        let mut cc = Command::new("cc");
        cc.args(["-c", "-o"]).arg(s.with_extension("o")).arg(&s).output().is_ok_and(|r| r.status.success())
    })
}

pub struct TestDir {
    pub dir: tempfile::TempDir,
    pub objects: Vec<PathBuf>,
}

impl Default for TestDir {
    fn default() -> Self {
        Self::new()
    }
}

impl TestDir {
    pub fn with_tools(tools: &[&str]) -> Option<Self> {
        crate::elf_tools::tools_available(tools).then(Self::new)
    }

    pub fn with_tools_quiet(tools: &[&str]) -> Option<Self> {
        tools.iter().all(|tool| crate::elf_tools::available(tool)).then(Self::new)
    }

    pub fn requiring(tools: &[&str], reason: &str) -> Option<Self> {
        Self::with_tools_quiet(tools).or_else(|| crate::skip(reason))
    }

    pub fn x86_64() -> Option<Self> {
        Self::x86_64_quiet().or_else(|| crate::skip("host cannot assemble/run x86-64 Linux ELF"))
    }

    pub fn x86_64_quiet() -> Option<Self> {
        elf_x86_64_host().then(Self::new)
    }

    pub fn new() -> Self {
        TestDir { dir: tempfile::tempdir().expect("create temp dir"), objects: Vec::new() }
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    /// The directory holding output `name`'s default relink cache.
    pub fn cache_dir(&self, name: &str) -> PathBuf {
        default_cache_dir(&self.path(name))
    }

    #[track_caller]
    pub fn write(&self, name: &str, contents: impl AsRef<[u8]>) -> PathBuf {
        let path = self.path(name);
        std::fs::write(&path, contents).unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
        path
    }

    /// Compile with the default flags and add the result to the link line.
    pub fn add_source(&mut self, name: &str, source: &str) -> PathBuf {
        self.compile(name, source, &[])
    }

    /// Build a standalone object with the default flags.
    pub fn object(&mut self, name: &str, source: &str) -> PathBuf {
        self.obj(name, source, &[])
    }

    /// Compile a source file (C or assembly, by extension) to an object file.
    pub fn compile(&mut self, name: &str, source: &str, extra_flags: &[&str]) -> PathBuf {
        self.compile_with("cc", name, source, &[], extra_flags)
    }

    /// Freestanding C++ with vague linkage and COMDATs.
    pub fn compile_cxx(&mut self, name: &str, source: &str, extra_flags: &[&str]) -> PathBuf {
        let flags = [
            "-ffreestanding",
            "-fno-pic",
            "-fno-exceptions",
            "-fno-rtti",
            "-fno-asynchronous-unwind-tables",
            "-fno-threadsafe-statics",
        ];
        self.compile_with("c++", name, source, &flags, extra_flags)
    }

    fn compile_with(&mut self, cc: &str, name: &str, source: &str, flags: &[&str], extra: &[&str]) -> PathBuf {
        let src = self.write(name, source);
        let obj = src.with_extension("o");
        let mut cmd = Command::new(cc);
        cmd.arg("-c").args(bald_test_support_lld::assembly_option(cc, name));
        output_ok(cmd.args(flags).args(extra).arg("-o").arg(&obj).arg(&src), &format!("{cc} for {name}"));
        self.objects.push(obj.clone());
        obj
    }

    /// Compile a source file without adding it to the link line (for archive
    /// members).
    pub fn obj(&mut self, name: &str, source: &str, extra_flags: &[&str]) -> PathBuf {
        let o = self.compile(name, source, extra_flags);
        self.objects.pop();
        o
    }

    /// Create an archive from member objects and add it to the link line.
    pub fn archive(&mut self, name: &str, members: &[&Path], ar_flags: &str) -> PathBuf {
        let path = self.path(name);
        output_ok(Command::new("ar").arg(ar_flags).arg(&path).args(members), "ar");
        self.objects.push(path.clone());
        path
    }

    pub fn link(&self, extra_args: &[&str]) -> (PathBuf, Output) {
        let exe = self.path("out");
        let mut command = Command::new(crate::bald_bfd_executable());
        let extra_args = bald_test_support_lld::take_elf_flavor(&mut command, extra_args);
        let out = command.arg("-o").arg(&exe).args(extra_args).args(&self.objects).output().expect("run bald");
        (exe, out)
    }

    pub fn link_ok(&self, extra_args: &[&str]) -> PathBuf {
        let (exe, out) = self.link(extra_args);
        assert!(out.status.success(), "bald failed:\n{}", String::from_utf8_lossy(&out.stderr));
        exe
    }
}

pub fn run(exe: &Path) -> Output {
    Command::new(exe).output().expect("run linked executable")
}

/// The directory holding `output`'s default relink cache: in the user's
/// cache directory, or beside an output in a `CACHEDIR.TAG` directory.
pub fn default_cache_dir(output: &Path) -> PathBuf {
    bald_default_cache::default_cache_directory(output).expect("a default cache directory")
}

/// Mark `dir` as a cache directory, as Cargo marks `target/`, so outputs
/// under it keep their default relink cache beside them. Call it before
/// asking [`default_cache_dir`] about anything in `dir`.
pub fn tag_cache_directory(dir: &Path) {
    std::fs::write(dir.join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55\n")
        .expect("write CACHEDIR.TAG");
}
