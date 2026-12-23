use bald_par::Once;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/elf_llvmgold/fixtures");

pub(super) struct Case {
    dir: TestDir,
    source: PathBuf,
    plugin: &'static Path,
}

impl Case {
    pub(super) fn new(source: &str, tools: &[&str]) -> Option<Self> {
        static PLUGIN: Once<Option<PathBuf>> = Once::new();
        let Some(plugin) = PLUGIN.get_or_init(clang_llvmgold_path).as_deref() else {
            eprintln!("skipping: {source}: clang's LLVMgold.so is unavailable");
            return None;
        };
        for tool in tools {
            // LLVM 19's llvm-lto2 only handles options after a subcommand.
            let probe: &[&str] = if *tool == "llvm-lto2" { &["run", "--help"] } else { &["--version"] };
            if !Command::new(llvm_tool(plugin, tool)).args(probe).output().is_ok_and(|out| out.status.success()) {
                eprintln!("skipping: {source}: {tool} is unavailable");
                return None;
            }
        }
        Some(Self { dir: TestDir::new(), source: Path::new(FIXTURES).join(source), plugin })
    }

    /// Start a test with the primary input assembled as tmp.o.
    pub(super) fn assembled(source: &str, tools: &[&str]) -> Option<Self> {
        let case = Self::new(source, tools)?;
        case.tool("llvm-as", &[case.source(), "-o", "tmp.o"]);
        Some(case)
    }

    /// Whether the plugin knows the option `name` (its option names are
    /// strings in the library). Says why a case skips when it does not.
    pub(super) fn plugin_knows(&self, name: &str) -> bool {
        let known = std::fs::read(self.plugin)
            .is_ok_and(|bytes| bytes.windows(name.len()).any(|window| window == name.as_bytes()));
        if !known {
            eprintln!("skipping: {}: {} has no {name} option", self.source.display(), self.plugin.display());
        }
        known
    }

    pub(super) fn llvm_assertions_enabled(&self) -> bool {
        let enabled = Command::new(llvm_tool(self.plugin, "llvm-config"))
            .arg("--assertion-mode")
            .output()
            .is_ok_and(|out| out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "ON");
        if !enabled {
            eprintln!("skipping: {}: requires an assertions-enabled LLVM build", self.source());
        }
        enabled
    }

    pub(super) fn llvm_at_least(&self, minimum: u32) -> bool {
        let version = self.tool("llvm-as", &["--version"]);
        let version = String::from_utf8_lossy(&version.stdout);
        let major = version.split_once("version ").and_then(|(_, value)| value.split('.').next());
        if major.and_then(|value| value.parse::<u32>().ok()).is_some_and(|major| major >= minimum) {
            return true;
        }
        eprintln!("skipping: {}: requires LLVM {minimum} or later", self.source());
        false
    }

    pub(super) fn opt_with_guids(&self, args: &[&str]) {
        let passes = self.tool("opt", &["--print-passes"]);
        let has_assign_guid = String::from_utf8_lossy(&passes.stdout).lines().any(|line| line.trim() == "assign-guid");
        if has_assign_guid {
            self.tool("opt", &["-passes=assign-guid"].into_iter().chain(args.iter().copied()).collect::<Vec<_>>());
        } else {
            // Older LLVM releases derive the GUIDs while reading the module.
            self.tool("opt", args);
        }
    }

    pub(super) fn source(&self) -> &str {
        self.source.to_str().unwrap()
    }

    pub(super) fn fixture(&self, name: &str) -> String {
        self.source.parent().unwrap().join(name).into_os_string().into_string().unwrap()
    }

    pub(super) fn path(&self, name: &str) -> PathBuf {
        self.dir.path(name)
    }

    pub(super) fn read(&self, name: &str) -> Vec<u8> {
        fs::read(self.path(name)).unwrap_or_else(|error| panic!("read {name}: {error}"))
    }

    pub(super) fn write(&self, name: &str, bytes: impl AsRef<[u8]>) {
        fs::write(self.path(name), bytes).unwrap_or_else(|error| panic!("write {name}: {error}"));
    }

    pub(super) fn tool(&self, program: &str, args: &[&str]) -> Output {
        self.run(Command::new(llvm_tool(self.plugin, program)).args(args), true)
    }

    pub(super) fn tool_stdin(&self, program: &str, args: &[&str], input: &str) -> Output {
        let file = File::open(self.path(input)).unwrap_or_else(|error| panic!("open {input}: {error}"));
        self.run(Command::new(llvm_tool(self.plugin, program)).args(args).stdin(file), true)
    }

    pub(super) fn tool_error(&self, program: &str, args: &[&str]) -> Output {
        self.run(Command::new(llvm_tool(self.plugin, program)).args(args), false)
    }

    fn plugin_link(&self) -> Command {
        let mut command = self.link_command();
        command.arg("-plugin").arg(self.plugin);
        command
    }

    pub(super) fn link(&self, args: &[&str]) -> Output {
        self.run(self.plugin_link().args(args), true)
    }

    pub(super) fn link_x86_64(&self, args: &[&str]) -> Output {
        self.run(self.plugin_link().args(["-m", "elf_x86_64"]).args(args), true)
    }

    pub(super) fn thin_lto(&self, args: &[&str]) -> Output {
        self.run(self.plugin_link().args(["-m", "elf_x86_64", "--plugin-opt=thinlto"]).args(args), true)
    }

    pub(super) fn link_native(&self, args: &[&str]) {
        // Keep plugin discovery out of the native control link.
        self.run(self.link_command().args(args), true);
    }

    pub(super) fn link_error(&self, args: &[&str]) -> Output {
        self.run(self.plugin_link().args(args), false)
    }

    pub(super) fn check(&self, input: &[u8], args: &[&str]) {
        self.write("filecheck-input", input);
        self.check_file("filecheck-input", args);
    }

    pub(super) fn check_file(&self, input: &str, args: &[&str]) {
        self.tool("FileCheck", &["--input-file", input].into_iter().chain(args.iter().copied()).collect::<Vec<_>>());
    }

    fn link_command(&self) -> Command {
        let mut command = Command::new(bald_bfd_executable());
        command.arg("--no-incremental").env("BALD_CACHE", "0");
        command
    }

    fn run(&self, command: &mut Command, success: bool) -> Output {
        command.current_dir(self.dir.dir.path());
        let output = command.output().unwrap_or_else(|error| panic!("{command:?}: {error}"));
        assert!(
            output.status.code().is_some() && output.status.success() == success,
            "{command:?} returned {}\nstdout:\n{}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        output
    }
}

fn llvm_tool(plugin: &Path, program: &str) -> PathBuf {
    // Ubuntu links /usr/lib/LLVMgold.so to the plugin in LLVM's own prefix.
    let plugin = plugin.canonicalize().unwrap();
    let beside_plugin = plugin.parent().unwrap().join("../bin").join(program);
    if beside_plugin.is_file() { beside_plugin } else { program.into() }
}

pub(super) fn age_file(path: &Path) {
    use std::fs::{FileTimes, OpenOptions};
    use std::time::{Duration, SystemTime};

    let file = OpenOptions::new().create(true).write(true).truncate(false).open(path).unwrap();
    let past = SystemTime::now() - Duration::from_hours(24);
    file.set_times(FileTimes::new().set_accessed(past).set_modified(past)).unwrap();
}

pub(super) fn combined_output(output: Output) -> Vec<u8> {
    [output.stdout, output.stderr].concat()
}

pub(super) fn count_entries(dir: &Path, prefix: &str) -> usize {
    fs::read_dir(dir)
        .unwrap()
        .filter(|entry| entry.as_ref().unwrap().file_name().as_encoded_bytes().starts_with(prefix.as_bytes()))
        .count()
}

pub(super) fn line_count(bytes: &[u8]) -> usize {
    bytes.split_inclusive(|&byte| byte == b'\n').count()
}

pub(super) fn remove_if_present(result: std::io::Result<()>) {
    if let Err(error) = result {
        assert_eq!(error.kind(), std::io::ErrorKind::NotFound, "{error}");
    }
}
