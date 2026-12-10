use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/elf_llvmgold/fixtures");

pub(super) struct Case {
    dir: TestDir,
    source: PathBuf,
    plugin: &'static Path,
}

impl Case {
    pub(super) fn new(source: &str, tools: &[&str]) -> Option<Self> {
        static PLUGIN: OnceLock<Option<PathBuf>> = OnceLock::new();
        let Some(plugin) = PLUGIN.get_or_init(clang_llvmgold_path).as_deref() else {
            eprintln!("skipping {source}: clang's LLVMgold.so is unavailable");
            return None;
        };
        for tool in tools {
            if !Command::new(llvm_tool(plugin, tool)).arg("--version").output().is_ok_and(|out| out.status.success()) {
                eprintln!("skipping {source}: {tool} is unavailable");
                return None;
            }
        }
        Some(Self { dir: TestDir::new(), source: Path::new(FIXTURES).join(source), plugin })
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

    pub(super) fn link(&self, args: &[&str]) -> Output {
        self.run(Command::new(bald_bfd_executable()).arg("-plugin").arg(self.plugin).args(args), true)
    }

    pub(super) fn link_error(&self, args: &[&str]) -> Output {
        self.run(Command::new(bald_bfd_executable()).arg("-plugin").arg(self.plugin).args(args), false)
    }

    pub(super) fn check(&self, input: &[u8], args: &[&str]) {
        self.write("filecheck-input", input);
        self.check_file("filecheck-input", args);
    }

    pub(super) fn check_file(&self, input: &str, args: &[&str]) {
        self.tool("FileCheck", &["--input-file", input].into_iter().chain(args.iter().copied()).collect::<Vec<_>>());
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
    let beside_plugin = plugin.parent().unwrap().join("../bin").join(program);
    if beside_plugin.is_file() { beside_plugin } else { program.into() }
}

pub(super) fn combined_output(output: Output) -> Vec<u8> {
    [output.stdout, output.stderr].concat()
}
