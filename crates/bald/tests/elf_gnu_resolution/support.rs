//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_drivers::{CheckedCommand, ScratchDir, command_in, scratch_dir, uncached_in};
use bald_test_support_host_tools::{gnu_ld, ok, works};
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::Output;

pub(crate) const MAIN_CALLS_P2: &str =
    "#include <stdio.h>\nextern void p2(void);\nint main(void) { puts(\"main\"); p2(); return 0; }\n";

pub(crate) const MAIN_CALLS_P0: &str =
    "#include <stdio.h>\nextern void p0(void);\nint main(void) { puts(\"main\"); p0(); return 0; }\n";

pub(crate) const MAIN_PRINTS_ONLY: &str = "#include <stdio.h>\nint main(void) { puts(\"main\"); return 0; }\n";

pub(crate) const MAIN_CALLS_HOOK_ALIAS: &str =
    "#include <stdio.h>\nextern const char *hook_alias(void);\nint main(void) { puts(hook_alias()); return 0; }\n";

pub(crate) const HEAP_MAIN: &str = "#include <stdio.h>\nextern char heap_base[], big_heap[], small_heap[];\n\
    int main(void) { puts(heap_base == big_heap ? \"big\" : heap_base == small_heap ? \"small\" : \"own\"); return 0; }\n";

pub(crate) const HEAP_SCRIPT: &str =
    "SECTIONS\n{\n  .text.extra : { *(.text.extra) }\n  PROVIDE(heap_base = small_heap);\n}\nINSERT AFTER .text;\n";

pub(crate) const COMMON_WITH_GET: &str = "__attribute__((common)) long s[1];\nlong get(void) { return s[0]; }\n";

/// A scratch directory with `bald/ld` and `ref/ld` (GNU ld 2.44) for `gcc -B`.
pub(crate) struct GnuCase {
    pub(crate) dir: ScratchDir,
}

impl GnuCase {
    pub(crate) fn with_tools(tools: &[&str]) -> Option<Self> {
        if !bald_test_support_host_tools::have(tools) {
            return None;
        }
        Self::stage()
    }

    pub(crate) fn stage() -> Option<Self> {
        if !gnu_ld().is_file() {
            eprintln!("skipping: GNU ld 2.44 missing");
            return None;
        }
        let dir = scratch_dir();
        for (sub, target) in [("bald", bald_bfd_executable()), ("ref", gnu_ld())] {
            std::fs::create_dir_all(dir.join(sub)).unwrap();
            bald_test_support_lld::stage_elf_linker(&target, dir.join(sub).join("ld")).unwrap();
        }
        Some(Self { dir })
    }

    pub(crate) fn gcc(&self, args: &[&str]) {
        command_in("gcc", &self.dir).args(args).checked_output();
    }

    /// `driver` is gcc, possibly under a timeout. Keep the output after
    /// the inputs, as in the original compiler-driver invocations.
    pub(crate) fn link(&self, driver: &mut Command, linker: &str, args: &[&str]) -> Result<PathBuf, String> {
        let exe = self.dir.join(format!("{linker}.out"));
        let result = driver
            .arg(format!("-B{}/", self.dir.join(linker).display()))
            .args(args)
            .output_file(&exe)
            .output()
            .unwrap();
        if result.status.success() { Ok(exe) } else { Err(String::from_utf8_lossy(&result.stderr).into_owned()) }
    }
}

/// Driver invocations with a relative output before the inputs.
pub(crate) fn run_program(dir: &Path, driver: &mut Command, exe: &str, args: &[&str]) -> Result<String, String> {
    let out = driver.args(["-o", exe]).args(args).env("BALD_CACHE", "0").current_dir(dir).output().unwrap();
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    let run = command_in(dir.join(exe), dir).env("LD_LIBRARY_PATH", dir).output().unwrap();
    if !run.status.success() {
        return Err(format!("{exe} exited with {}", run.status));
    }
    Ok(String::from_utf8_lossy(&run.stdout).into_owned())
}

pub(crate) fn assert_clean(failures: &[String]) {
    let failures: Vec<_> = failures.iter().filter(|f| !f.is_empty()).collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Drive `bin/ld` and run the resulting program with libraries from the fixture.
pub(crate) fn run_with_bald(dir: &Path, flags: &[&str], args: &[&str]) -> String {
    uncached_in("gcc", dir)
        .arg(format!("-B{}", dir.join("bin").display()))
        .args(flags)
        .args(args)
        .args(["-o", "prog"])
        .checked_output();
    Command::new(dir.join("prog")).env("LD_LIBRARY_PATH", dir).checked_stdout()
}

/// Link with `gcc -B<dir>/<linker>` into `<linker>.out`.
pub(crate) fn gcc_link(dir: &Path, linker: &str, args: &[&str]) -> Command {
    let mut command = uncached_in("gcc", dir);
    command.arg(format!("-B{}", dir.join(linker).display())).args(args).args(["-o", &format!("{linker}.out")]);
    command
}

/// Matching DT_NEEDED names in the order printed by readelf.
pub(crate) fn needed_matching(dir: &Path, file: &str, keep: impl Fn(&str) -> bool) -> Vec<String> {
    let out = run_ok(Command::new("readelf").args(["-dW", file]).current_dir(dir), "readelf -d");
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|line| line.contains("(NEEDED)"))
        .filter_map(|line| line.split('[').nth(1))
        .map(|name| name.trim_end_matches(']'))
        .filter(|name| keep(name))
        .map(str::to_owned)
        .collect()
}

pub(crate) fn run_linked(dir: &Path, linker: &str) -> String {
    let run = Command::new(dir.join(format!("{linker}.out"))).env("LD_LIBRARY_PATH", dir).output().unwrap();
    assert!(run.status.success(), "{linker} program failed: {}", String::from_utf8_lossy(&run.stderr));
    String::from_utf8_lossy(&run.stdout).into_owned()
}

/// Link `args` with `gcc -B<dir>/<linker>` into `<linker>.out`; on success
/// return the program's output.
pub(crate) fn gcc_link_and_run(dir: &Path, linker: &str, args: &[&str]) -> Result<String, String> {
    let link = gcc_link(dir, linker, args).output().unwrap();
    if !link.status.success() {
        return Err(String::from_utf8_lossy(&link.stderr).into_owned());
    }
    Ok(run_linked(dir, linker))
}

/// GCC's LTO plugin, which `gcc -flto` hands to the linker.
pub(crate) fn have_gcc_lto() -> bool {
    let output = Command::new("gcc").arg("-print-prog-name=liblto_plugin.so").output();
    let found = output.is_ok_and(|output| {
        let path = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        Path::new(&path).is_file()
            || Command::new("gcc")
                .arg("-print-file-name=liblto_plugin.so")
                .output()
                .is_ok_and(|o| Path::new(String::from_utf8_lossy(&o.stdout).trim()).is_file())
    });
    if !found {
        eprintln!("skipping: GCC LTO plugin missing");
    }
    found
}

/// A directory holding `ld`, for `gcc -B<dir>`.
pub(crate) fn linker_dir(root: &Path, name: &str, target: &Path) -> PathBuf {
    let dir = root.join(name);
    std::fs::create_dir_all(&dir).expect("linker dir");
    if target.file_name().is_some_and(|name| name == "ld.bfd") && target != Path::new("ld.bfd") {
        bald_test_support_base::stage_bfd_linker(target, dir.join("ld")).expect("stage ld.bfd");
    } else {
        bald_test_support_lld::stage_elf_linker(target, dir.join("ld")).expect("symlink ld");
    }
    dir
}

/// Reference first, then bald. Stage once even when comparing several scripts.
pub(crate) struct Linkers<'a> {
    dir: &'a Path,
    bins: [(&'static str, PathBuf); 2],
}

impl<'a> Linkers<'a> {
    pub(crate) fn new(dir: &'a Path, reference: &Path) -> Self {
        let bins =
            [("ref", linker_dir(dir, "ref", reference)), ("bald", linker_dir(dir, "bald", &bald_bfd_executable()))];
        Self { dir, bins }
    }

    pub(crate) fn run(&self, args: &[&str], label: &str, inspect: impl Fn(&Path, &Output) -> String) -> [String; 2] {
        self.bins.each_ref().map(|(side, bin)| {
            let exe = self.dir.join(format!("{side}.out"));
            run_ok(
                command_in("gcc", self.dir).arg(format!("-B{}", bin.display())).args(args).output_file(&exe),
                &format!("{side} {label}"),
            );
            let run = run_ok(&mut Command::new(&exe), &format!("{side} run"));
            inspect(&exe, &run)
        })
    }

    pub(crate) fn stdout(&self, args: &[&str], label: &str) -> [String; 2] {
        self.run(args, label, |_, run| String::from_utf8_lossy(&run.stdout).into_owned())
    }
}

/// The `DT_NEEDED` entries of `path`, without `libc.so.6`, from `readelf -d`.
pub(crate) fn needed(path: &Path) -> Vec<String> {
    let Ok(out) = Command::new("readelf").arg("-d").arg(path).output() else {
        return vec!["<readelf missing>".to_owned()];
    };
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|line| line.contains("(NEEDED)"))
        .filter_map(|line| line.split('[').nth(1).and_then(|rest| rest.split(']').next()))
        .filter(|name| *name != "libc.so.6")
        .map(str::to_owned)
        .collect()
}

/// Writes `files` into a fresh directory, compiles every `.c` file with
/// `gcc -O1 -c` (`.fpic.c` files with `-fPIC`), runs `prepare` (archives,
/// shared libraries; `gcc` steps use GNU ld) and links `gcc <args>` with GNU
/// ld 2.44 (`args[0]`) and with bald (`args[1]`). Returns, per linker, the
/// program's output or `link failed: <stderr>`.
pub(crate) fn gnu_and_bald(files: &[(&str, &str)], prepare: &[&[&str]], args: [&[&str]; 2]) -> Option<[String; 2]> {
    if !tools_available(&["gcc", "ar"]) {
        return None;
    }
    let Some(reference) = reference_gnu_ld() else {
        eprintln!("skipping: GNU ld 2.44 is not available");
        return None;
    };
    let dir = &scratch_dir();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).expect("write input");
        if let Some(stem) = name.strip_suffix(".c") {
            let mut cc = Command::new("gcc");
            cc.current_dir(dir).args(["-O1", "-c", name, "-o"]).arg(format!("{}.o", stem.trim_end_matches(".fpic")));
            if stem.ends_with(".fpic") {
                cc.arg("-fPIC");
            }
            run_ok(&mut cc, "gcc -c");
        }
    }
    let ref_dir = linker_dir(dir, "ref", &reference);
    let bald_dir = linker_dir(dir, "bald", &bald_bfd_executable());
    for step in prepare {
        let mut command = Command::new(step[0]);
        command.current_dir(dir).args(&step[1..]);
        if step[0] == "gcc" {
            command.arg(format!("-B{}", ref_dir.display()));
        }
        run_ok(&mut command, "prepare inputs");
    }
    let mut outputs = [String::new(), String::new()];
    for (slot, (side, ld_dir, args)) in
        outputs.iter_mut().zip([("ref", &ref_dir, args[0]), ("bald", &bald_dir, args[1])])
    {
        let exe = dir.join(format!("{side}.out"));
        let link = uncached_in("gcc", dir)
            .arg(format!("-B{}", ld_dir.display()))
            .args(args)
            .output_file(&exe)
            .output()
            .expect("spawn gcc");
        *slot = if link.status.success() {
            let run = Command::new(&exe).current_dir(dir).env("LD_LIBRARY_PATH", dir).output().expect("run");
            String::from_utf8_lossy(&run.stdout).into_owned()
        } else {
            format!("link failed: {}", String::from_utf8_lossy(&link.stderr))
        };
    }
    Some(outputs)
}

pub(crate) fn default_script_with(reference: &Path, statement: &str) -> String {
    let verbose = run_ok(Command::new(reference).arg("--verbose"), "ld --verbose");
    let text = String::from_utf8_lossy(&verbose.stdout);
    let parts: Vec<&str> = text.split("==================================================").collect();
    assert!(parts.len() >= 3, "ld --verbose prints its default script");
    let default: String =
        parts[1].lines().filter(|line| !line.contains("SEARCH_DIR")).map(|line| format!("{line}\n")).collect();
    assert!(default.contains("\nSECTIONS\n{\n"), "default script layout");
    default.replacen("\nSECTIONS\n{\n", &format!("\n{statement}\nSECTIONS\n{{\n"), 1)
}

/// Stage bald as bin/ld for gcc -B, and as bin/ld.bfd for clang -fuse-ld=bfd when requested.
pub(crate) fn driver_dir(names: &[&str]) -> ScratchDir {
    let dir = scratch_dir();
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    for name in names {
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), bin.join(name)).unwrap();
    }
    dir
}

/// Stage bald's GNU personality and, when installed, the suite's GNU ld 2.44.
pub(crate) fn scratch(reference: &Path) -> ScratchDir {
    let dir = scratch_dir();
    for sub in ["bald", "ref"] {
        std::fs::create_dir_all(dir.join(sub)).unwrap();
    }
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join("bald/ld")).unwrap();
    if reference.is_file() {
        bald_test_support_lld::stage_elf_linker(reference, dir.join("ref/ld")).unwrap();
    }
    dir
}

pub(crate) fn system_reference(reason: &str) -> Option<PathBuf> {
    let reference = bald_test_support_elf::elf_script::system_ld_path();
    if reference.is_none() {
        eprintln!("skipping: GNU reference unavailable for {reason}");
    }
    reference
}

pub(crate) fn configured_reference() -> Option<PathBuf> {
    let path = gnu_ld();
    if !path.exists() {
        eprintln!("skipping: GNU ld 2.44 is not available");
        return None;
    }
    Some(path)
}

pub(crate) fn reference_gnu_ld() -> Option<PathBuf> {
    let path = PathBuf::from("/opt/bald-test/binutils-2.44/bin/ld");
    path.exists().then_some(path)
}

pub(crate) fn run_ok(command: &mut Command, what: &str) -> Output {
    command.env("BALD_CACHE", "0").checked_as(what)
}

pub(crate) const GNU_LD: &str = "/opt/bald-test/binutils-2.44/bin/ld";

#[derive(Clone, Copy)]
pub(crate) struct Style {
    pub(crate) search_here: bool,
    pub(crate) run_ok: bool,
    pub(crate) exit_line: bool,
    pub(crate) needed: bool,
    pub(crate) dlopen: Option<&'static str>,
}

/// A scratch directory with `bald/ld` and `gnu/ld` driver directories.
pub(crate) struct LtoCase {
    pub(crate) dir: ScratchDir,
    style: Style,
}

impl LtoCase {
    /// `None` (test skipped) when gcc or ar is missing.
    pub(crate) fn new(style: Style) -> Option<Self> {
        Self::with_gnu(style, Path::new(GNU_LD))
    }

    pub(crate) fn with_gnu(style: Style, reference: &Path) -> Option<Self> {
        if !works("gcc", &["--version"]) || !works("ar", &["--version"]) {
            eprintln!("skipping: gcc or ar unavailable");
            return None;
        }
        Some(Self::unchecked(style, reference))
    }

    /// A scratch directory; `None` (test skipped) when `gcc -flto` (and, for
    /// `clang`, clang with the LLVM gold plugin) cannot be used here.
    pub(crate) fn new_lto(style: Style, clang: bool) -> Option<Self> {
        Self::with_gnu_lto(style, clang, Path::new(GNU_LD))
    }

    pub(crate) fn with_gnu_lto(style: Style, clang: bool, reference: &Path) -> Option<Self> {
        let case = Self::unchecked(style, reference);
        let dir = &case.dir;
        std::fs::write(dir.join("probe.c"), "int probe(void) { return 0; }\n").unwrap();
        let mut ok = works("ar", &["--version"]) && compile_lto_probe(dir, "gcc", &[], "probe.o");
        if clang {
            ok &= compile_lto_probe(dir, "clang", &[], "probe_ir.o") && llvm_gold();
        }
        if !ok {
            eprintln!("skipping: gcc -flto, clang LLVMgold or ar unavailable");
            return None;
        }
        Some(case)
    }

    pub(crate) fn unchecked(style: Style, reference: &Path) -> Self {
        let dir = scratch_dir();
        for (name, linker) in [("bald", bald_bfd_executable()), ("gnu", reference.to_path_buf())] {
            let bin = dir.join(name);
            std::fs::create_dir(&bin).unwrap();
            if name == "bald" {
                bald_test_support_base::stage_bfd_linker(&linker, bin.join("ld")).unwrap();
            } else {
                for alias in ["ld", "ld.bfd"] {
                    bald_test_support_lld::stage_elf_linker(&linker, bin.join(alias)).unwrap();
                }
            }
        }
        Self { dir, style }
    }

    /// Report all driver mismatches together, after checking each available plugin.
    pub(crate) fn check_drivers(&self, check: impl FnMut(&str) -> String) {
        let failures: Vec<_> = self.lto_drivers().map(check).collect();
        assert_clean(&failures);
    }

    pub(crate) fn lto_drivers(&self) -> impl Iterator<Item = &'static str> + '_ {
        ["gcc", "clang"].into_iter().filter(|driver| {
            let available = self.lto(driver);
            if !available {
                eprintln!("skipping {driver}: no -flto support");
            }
            available
        })
    }

    /// Whether `driver -flto` objects can be built and linked here (for
    /// clang: the LLVM gold plugin is installed).
    pub(crate) fn lto(&self, driver: &str) -> bool {
        self.write("probe.c", "int probe(void) { return 0; }\n");
        let built = compile_lto_probe(&self.dir, driver, &[], "probe_ir.o");
        let plugin = driver != "clang" || llvm_gold();
        built && plugin
    }

    pub(crate) fn write(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    pub(crate) fn run(&self, program: &str, args: &[&str]) {
        Command::new(program).args(args).current_dir(&self.dir).checked_output();
    }

    /// `<driver> -B<linker>/ <args> -o <out>` (see `Style`), then runs the
    /// program: its output, or `link failed: <diagnostics>`.
    pub(crate) fn link_and_run(&self, linker: &str, driver: &str, out: &str, args: &[&str]) -> String {
        let mut command = Command::new(driver);
        if driver == "clang" {
            command.arg("-fuse-ld=bfd");
        }
        command.arg(format!("-B{}/{linker}/", self.dir.display()));
        if self.style.search_here {
            command.arg("-L.").args(args).arg(format!("-Wl,-rpath,{}", self.dir.display()));
        } else {
            command.arg("-O1").args(args);
        }
        let link = command.arg("-o").arg(out).current_dir(&self.dir).env("BALD_CACHE", "0").output().unwrap();
        if !link.status.success() {
            return format!("link failed: {}", String::from_utf8_lossy(&link.stderr));
        }
        let mut run = match self.style.dlopen {
            Some(source) if args.contains(&"-shared") => {
                if !self.dir.join("drv").exists() {
                    self.write("drv.c", source);
                    self.run("gcc", &["-O1", "drv.c", "-o", "drv", "-ldl"]);
                }
                let mut run = Command::new(self.dir.join("drv"));
                run.arg(self.dir.join(out));
                run
            }
            _ => Command::new(self.dir.join(out)),
        };
        run.current_dir(&self.dir);
        if !self.style.search_here {
            run.env("LD_LIBRARY_PATH", &self.dir);
        }
        let run = run.output().unwrap();
        if self.style.run_ok {
            assert!(run.status.success(), "{linker} {out} runtime failed: {run:?}");
        }
        let mut text = String::from_utf8_lossy(&run.stdout).into_owned();
        if self.style.exit_line && !run.status.success() {
            text.push_str(&format!("exit: {}\n", run.status));
        }
        if self.style.needed {
            text.push_str(&format!("needed: {}\n", needed(&self.dir.join(out)).join(" ")));
        }
        text
    }

    /// COMMON probes are optional for claim-file-v2 and retained by legacy hooks.
    pub(crate) fn check_probe(&self, out: &str, args: &[&str], known: &[&str]) -> String {
        let gnu = self.link_and_run("gnu", "gcc", &format!("{out}.gnu"), args);
        assert!(known.contains(&gnu.as_str()), "GNU probe behavior changed ({out}): {gnu:?}");
        // The last is GCC's claim-file-v2 result: an archive member only
        // inspected for a COMMON contributes nothing, as without LTO. Bald
        // gives it with either hook (GNU ld PR 32083).
        let expected = known.last().unwrap();
        let bald = self.link_and_run("bald", "gcc", &format!("{out}.bald"), args);
        if bald == *expected { String::new() } else { format!("{out}: expected {expected:?}, bald gave {bald:?}") }
    }

    /// Links with bald; when GNU ld 2.44 is installed, first checks that it
    /// still gives `expected`. Returns a failure line, or an empty string.
    pub(crate) fn check(&self, driver: &str, out: &str, args: &[&str], expected: &str, why: &str) -> String {
        if Path::new(GNU_LD).is_file() {
            let reference = self.link_and_run("gnu", driver, &format!("{out}.gnu"), args);
            assert_eq!(reference, expected, "GNU ld 2.44 reference changed ({out})");
        }
        self.check_bald(driver, out, args, expected, why)
    }

    /// Links with bald alone, where GNU ld 2.44 gives a wrong result.
    pub(crate) fn check_bald(&self, driver: &str, out: &str, args: &[&str], expected: &str, why: &str) -> String {
        let bald = self.link_and_run("bald", driver, &format!("{out}.bald"), args);
        if bald != expected {
            return format!("{out}: {why}: expected {expected:?}, bald gave {bald:?}");
        }
        String::new()
    }
}

pub(crate) fn compile_lto_probe(dir: &Path, driver: &str, flags: &[&str], output: &str) -> bool {
    command_in(driver, dir)
        .args(flags)
        .args(["-flto", "-c", "probe.c", "-o", output])
        .output()
        .is_ok_and(|out| out.status.success())
}

pub(crate) fn gcc_probe(dir: &Path, flags: &[&str]) -> bool {
    std::fs::write(dir.join("probe.c"), "int probe(void) { return 0; }\n").unwrap();
    let ok = compile_lto_probe(dir, "gcc", flags, "probe.o");
    if !ok {
        eprintln!("skipping: gcc -flto unavailable");
    }
    ok
}

fn llvm_gold() -> bool {
    bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path().is_some()
}

/// A scratch directory with `bald/` (bald as `ld`, `ld.bfd` and `ld.lld`)
/// and `ref/` (GNU ld 2.44 as `ld`/`ld.bfd` when installed, LLD 23 as
/// `ld.lld`).
pub(crate) struct ProvideCase {
    pub(crate) dir: ScratchDir,
}

impl ProvideCase {
    pub(crate) fn new() -> Self {
        let dir = scratch_dir();
        for sub in ["bald", "ref"] {
            std::fs::create_dir_all(dir.join(sub)).unwrap();
        }
        bald_test_support_base::bald_as(&dir.join("bald"), "ld");
        bald_test_support_base::bald_as(&dir.join("bald"), "ld.lld");
        if gnu_ld().is_file() {
            for name in ["ld", "ld.bfd"] {
                bald_test_support_lld::stage_elf_linker(gnu_ld(), dir.join("ref").join(name)).unwrap();
            }
        }
        bald_test_support_lld::stage_elf_linker(reference_lld_path(Flavor::LdLld), dir.join("ref").join("ld.lld"))
            .unwrap();
        Self { dir }
    }

    pub(crate) fn write(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    pub(crate) fn compile(&self, compiler: &str, flags: &[&str], file: &str, out: &str, text: &str) {
        self.write(file, text);
        ok(
            Command::new(compiler).arg("-O1").args(flags).args(["-c", file, "-o", out]).current_dir(&self.dir),
            compiler,
        );
    }

    pub(crate) fn ar(&self, archive: &str, members: &[&str]) {
        Command::new("ar").arg("rcs").arg(archive).args(members).current_dir(&self.dir).checked_output();
    }

    /// Link with `driver` through `<linker>/ld` (GNU personality) or
    /// `<linker>/ld.lld` (`lld`), then run the program.
    pub(crate) fn link_and_run(&self, driver: &str, linker: &str, lld: bool, args: &[&str]) -> Result<String, String> {
        let exe = format!("{linker}{}.out", if lld { "-lld" } else { "" });
        let mut command = Command::new(driver);
        if lld {
            command.arg("-fuse-ld=lld").arg(format!("--ld-path={}", self.dir.join(linker).join("ld.lld").display()));
        } else {
            command.arg(format!("-B{}/", self.dir.join(linker).display()));
        }
        run_program(&self.dir, &mut command, &exe, args)
    }

    pub(crate) fn reference_gnu(&self) -> bool {
        gnu_ld().is_file()
    }

    pub(crate) fn gcc_lto(&self, flags: &[&str]) -> bool {
        gcc_probe(&self.dir, flags)
    }

    pub(crate) fn provide_default(&self, main_flags: &[&str]) {
        self.compile(
            "gcc",
            main_flags,
            "main.c",
            "main.o",
            "#include <stdio.h>\nextern const char *f0(void);\nint main(void) { puts(f0()); return 0; }\n",
        );
        self.compile("gcc", &[], "m.c", "m.o", "const char *m_a13(void) { return \"m_a13\"; }\n");
        self.compile(
            "gcc",
            &[],
            "a00.c",
            "a00.o",
            "#include <stdio.h>\nconst char *f0(void) { return \"a00\"; }\n\
             __attribute__((constructor)) static void c(void) { puts(\"ctor a00\"); }\n",
        );
        self.ar("libz.a", &["a00.o"]);
        self.write("alias.ld", "PROVIDE(f0 = m_a13);\n");
    }
}

pub(crate) fn archive(dir: &Path, archive: &str, members: &[&str]) {
    let objects = members.iter().map(|member| format!("{member}.o"));
    Command::new("ar").arg("rcs").arg(archive).args(objects).current_dir(dir).checked_output();
}

pub(crate) fn cc(dir: &Path, stem: &str, flags: &[&str], source: &str) {
    cc_with(dir, stem, &["-O1"], flags, source);
}

pub(crate) fn cc_with(dir: &Path, stem: &str, defaults: &[&str], flags: &[&str], source: &str) {
    run_ok(&mut compile_gcc(dir, stem, defaults, flags, source), "gcc -c");
}

/// Build a GCC compile command without changing the caller's cache or diagnostic policy.
pub(crate) fn compile_gcc(dir: &Path, stem: &str, defaults: &[&str], flags: &[&str], source: &str) -> Command {
    std::fs::write(dir.join(format!("{stem}.c")), source).unwrap();
    let mut command = command_in("gcc", dir);
    command.args(defaults).args(flags).args(["-c", &format!("{stem}.c"), "-o", &format!("{stem}.o")]);
    command
}

/// GNU ld 2.44's own default PIE script (`ld --verbose -pie`) with
/// `statement` added at the top of its `SECTIONS` block: the usual way a
/// hosted project ships a complete `-T` script of its own.
pub(crate) fn full_script(statement: &str) -> String {
    let out = Command::new(gnu_ld()).args(["--verbose", "-pie"]).checked_as("ld --verbose");
    let text = String::from_utf8_lossy(&out.stdout);
    let body: Vec<&str> = text.split("==================================================").collect();
    assert!(body.len() >= 3, "ld --verbose prints its default script");
    let script: String =
        body[1].lines().filter(|line| !line.contains("SEARCH_DIR")).map(|line| format!("{line}\n")).collect();
    script.replacen("SECTIONS\n{\n", &format!("SECTIONS\n{{\n  {statement}\n"), 1)
}
