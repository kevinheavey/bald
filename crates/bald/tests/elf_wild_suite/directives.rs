//! Wild's test directives (`//#Name:value` lines in a test's primary source),
//! read into the configurations the runner links. The meaning of each
//! directive follows Wild's harness (`wild/tests/integration_tests.rs`); the
//! runner checks the subset listed in the README against GNU ld.

use std::path::{Path, PathBuf};

/// `$OUT_DIR` in arguments and templates: the link's build directory.
pub const OUT_DIR: &str = "$OUT_DIR";
/// `$O` in an input template: the built input's path.
pub const INPUT: &str = "$O";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Static,
    Dynamic,
    Unspecified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Driver {
    /// The linker run directly, with this output mode.
    Direct(Mode),
    /// The linker run by this compiler driver (`gcc`, `g++`, `clang`, `clang++`).
    Compiler(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputKind {
    Object,
    Relocatable,
    Archive,
    ThinArchive,
    Shared,
    LinkerScript,
    AugmentLinkerScript,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub path: PathBuf,
    pub args: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dep {
    pub kind: InputKind,
    pub files: Vec<SourceFile>,
    pub template: Option<Vec<String>>,
    /// `as(path)`: where the archive or shared object goes, under `$OUT_DIR`.
    pub output_path: Option<PathBuf>,
    pub auto_add: bool,
}

/// `ExpectSym`/`ExpectDynSym`: a symbol name and `key=value` properties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymExpect {
    pub name: String,
    pub props: Vec<(String, String)>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assertions {
    pub syms: Vec<SymExpect>,
    pub dynsyms: Vec<SymExpect>,
    pub no_syms: Vec<String>,
    pub no_dynsyms: Vec<String>,
    pub dynamic: Vec<String>,
    pub no_dynamic: Vec<String>,
    pub sections: Vec<String>,
    pub no_sections: Vec<String>,
    pub contains: Vec<String>,
    pub does_not_contain: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub test: String,
    pub name: String,
    pub src_dir: PathBuf,
    is_abstract: bool,
    /// The architectures named by `Arch`/`SkipArch`; `None` for all of them.
    pub arches: Option<Vec<String>>,
    pub variant: Option<String>,
    pub link_args: Vec<String>,
    pub post_link_args: Vec<String>,
    pub link_so_args: Vec<String>,
    pub comp_args: Vec<String>,
    pub comp_so_args: Vec<String>,
    pub driver: Driver,
    pub compiler: String,
    pub env: Vec<(String, String)>,
    pub so_single_linker: Option<String>,
    pub deps: Vec<Dep>,
    pub auto_add: bool,
    pub expect_error: bool,
    pub expect_error_wild: bool,
    pub run: bool,
    pub run_dyn_sym: Option<String>,
    pub remove_sections: Vec<String>,
    pub assertions: Assertions,
    pub requires_linker_plugin: bool,
    pub requires_compiler_flags: Vec<String>,
    pub requires_linker_flags: Vec<String>,
    pub requires_glibc_version: Option<String>,
    pub requires_thp: bool,
    /// Why the runner cannot reproduce this configuration (Wild-only
    /// features); each one needs a reviewed entry in `skips.txt`.
    pub unsupported: Vec<String>,
}

const ALL_ARCHES: [&str; 5] = ["x86_64", "aarch64", "riscv64", "loongarch64", "ppc64"];

impl Config {
    fn new(test: &str, src_dir: &Path) -> Self {
        Self {
            test: test.to_owned(),
            name: "default".to_owned(),
            src_dir: src_dir.to_owned(),
            is_abstract: false,
            arches: None,
            variant: None,
            // Wild's harness links with `-z now` by default.
            link_args: vec!["-z".to_owned(), "now".to_owned()],
            post_link_args: Vec::new(),
            link_so_args: Vec::new(),
            comp_args: Vec::new(),
            comp_so_args: Vec::new(),
            driver: Driver::Direct(Mode::Static),
            compiler: "gcc".to_owned(),
            env: Vec::new(),
            so_single_linker: None,
            deps: Vec::new(),
            auto_add: true,
            expect_error: false,
            expect_error_wild: false,
            run: true,
            run_dyn_sym: None,
            remove_sections: Vec::new(),
            assertions: Assertions::default(),
            requires_linker_plugin: false,
            requires_compiler_flags: Vec::new(),
            requires_linker_flags: Vec::new(),
            requires_glibc_version: None,
            requires_thp: false,
            unsupported: Vec::new(),
        }
    }

    pub fn full_name(&self) -> String {
        format!("{}/{}", self.test, self.name)
    }

    pub fn supports(&self, arch: &str) -> bool {
        self.arches.as_ref().is_none_or(|arches| arches.iter().any(|a| a == arch))
    }

    /// A file named by a directive: the test's own, else the shared `common` one.
    pub fn source_path(&self, name: &str) -> PathBuf {
        let own = self.src_dir.join(name);
        if own.exists() {
            return own;
        }
        let common = self.src_dir.parent().unwrap().join("common").join(name);
        if common.exists() { common } else { own }
    }

    fn unsupported(&mut self, why: impl Into<String>) {
        let why = why.into();
        if !self.unsupported.contains(&why) {
            self.unsupported.push(why);
        }
    }
}

fn words(arg: &str) -> impl Iterator<Item = String> + '_ {
    arg.split(' ').filter(|word| !word.is_empty()).map(str::to_owned)
}

fn parse_bool(arg: &str) -> Result<bool, String> {
    arg.parse().map_err(|_| format!("`{arg}` is not a boolean"))
}

/// The configurations of a test whose primary source is `path`, abstract
/// ones dropped. Directives before the first `Config` form one named `default`.
pub fn parse_configs(test: &str, path: &Path) -> Result<Vec<Config>, String> {
    let source = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let default = Config::new(test, path.parent().unwrap());
    let mut configs: Vec<Config> = Vec::new();
    let mut config = default.clone();
    for (line_number, line) in source.lines().enumerate() {
        let Some(rest) = line.trim().strip_prefix("//#") else { continue };
        let at = || format!("{}:{}", path.display(), line_number + 1);
        let (directive, arg) = rest.split_once(':').ok_or_else(|| format!("{}: no argument", at()))?;
        let arg = arg.trim();
        if matches!(directive, "Config" | "AbstractConfig") {
            if config != default {
                configs.push(config.clone());
            }
            let (name, base) = arg.split_once(':').map_or((arg, None), |(name, base)| (name, Some(base)));
            config = match base {
                Some(base) => {
                    let mut inherited = configs
                        .iter()
                        .rfind(|config| config.name == base)
                        .cloned()
                        .ok_or_else(|| format!("{}: unknown base config `{base}`", at()))?;
                    inherited.variant = None;
                    inherited
                }
                None => default.clone(),
            };
            config.is_abstract = directive == "AbstractConfig";
            name.clone_into(&mut config.name);
            continue;
        }
        apply(&mut config, directive, arg).map_err(|error| format!("{}: {directive}: {error}", at()))?;
    }
    configs.push(config);
    configs.retain(|config| !config.is_abstract);
    Ok(configs)
}

fn apply(config: &mut Config, directive: &str, arg: &str) -> Result<(), String> {
    let assertions = &mut config.assertions;
    match directive {
        "Variant" => config.variant = Some(arg.to_owned()),
        "LinkArgs" => {
            // `./file` names a file in the test's directory.
            let mut arg = arg.to_owned();
            if let Some((_, rest)) = arg.split_once("./") {
                let file = rest.split_once(' ').map_or(rest, |(file, _)| file).to_owned();
                let path = config.src_dir.join(&file);
                arg = arg.replace(&format!("./{file}"), &path.display().to_string());
            }
            // Wild's harness runs from its crate, where test files are under
            // `tests/sources/elf`.
            let sources = config.src_dir.parent().unwrap().display().to_string();
            config.link_args.extend(words(&arg.replace("tests/sources/elf", &sources)));
        }
        "PostLinkArgs" => config.post_link_args.extend(words(arg)),
        "LinkSoArgs" => config.link_so_args.extend(words(arg)),
        "CompArgs" => config.comp_args.extend(words(arg)),
        "CompSoArgs" => config.comp_so_args.extend(words(arg)),
        "LinkerDriver" => {
            config.driver = match arg {
                "none" => Driver::Direct(Mode::Static),
                "gcc" | "g++" | "clang" | "clang++" => Driver::Compiler(arg.to_owned()),
                _ => return Err(format!("unknown driver `{arg}`")),
            }
        }
        "Mode" => {
            let mode = match arg {
                "static" => Mode::Static,
                "dynamic" => Mode::Dynamic,
                "unspecified" => Mode::Unspecified,
                _ => return Err(format!("unknown mode `{arg}`")),
            };
            match &mut config.driver {
                Driver::Direct(current) => *current = mode,
                Driver::Compiler(_) => return Err("Mode with a compiler driver".to_owned()),
            }
        }
        "Compiler" => config.compiler = arg.to_owned(),
        "Env" => {
            let (name, value) = arg.split_once('=').ok_or("expected NAME=value")?;
            config.env.push((name.to_owned(), value.to_owned()));
        }
        "SoSingleLinker" => config.so_single_linker = Some(arg.to_owned()),
        "Arch" => config.arches = Some(arg.split(',').map(|a| a.trim().to_owned()).collect()),
        "SkipArch" => {
            let skipped: Vec<&str> = arg.split(',').map(str::trim).collect();
            let kept = ALL_ARCHES.iter().filter(|arch| !skipped.contains(arch)).map(|a| (*a).to_owned());
            config.arches = Some(kept.collect());
        }
        "ExpectError" => {
            config.expect_error = true;
            config.run = false;
        }
        "ExpectErrorWild" => {
            config.expect_error_wild = true;
            config.run = false;
        }
        "RunEnabled" => config.run = parse_bool(arg)?,
        "RunDynSym" => config.run_dyn_sym = Some(arg.to_owned()),
        "AutoAddObjects" => config.auto_add = parse_bool(arg)?,
        "RemoveSection" => config.remove_sections.push(arg.to_owned()),
        "ExpectSym" => assertions.syms.push(sym_expect(arg)),
        "ExpectDynSym" => assertions.dynsyms.push(sym_expect(arg)),
        "NoSym" => assertions.no_syms.push(arg.to_owned()),
        "NoDynSym" => assertions.no_dynsyms.push(arg.to_owned()),
        "ExpectDynamic" => assertions.dynamic.push(arg.split_whitespace().next().unwrap_or(arg).to_owned()),
        "NoDynamic" => assertions.no_dynamic.push(arg.to_owned()),
        "ExpectSection" => assertions.sections.push(arg.split_whitespace().next().unwrap_or(arg).to_owned()),
        "NoSection" => assertions.no_sections.push(arg.to_owned()),
        "Contains" => assertions.contains.push(arg.to_owned()),
        "DoesNotContain" => assertions.does_not_contain.push(arg.to_owned()),
        "RequiresLinkerPlugin" => config.requires_linker_plugin = parse_bool(arg)?,
        "RequiresCompilerFlags" => config.requires_compiler_flags.extend(words(arg)),
        "RequiresLinkerFlags" => config.requires_linker_flags.extend(words(arg)),
        "RequiresGlibcVersion" => config.requires_glibc_version = Some(arg.to_owned()),
        "RequiresTransparentHugePages" => config.requires_thp = parse_bool(arg)?,
        "Object" | "Relocatable" | "Archive" | "ThinArchive" | "Shared" | "LinkerScript" | "AugmentLinkerScript" => {
            let dep = dependency(config, directive, arg)?;
            if dep.files.iter().any(|file| file.path.extension().is_some_and(|ext| ext == "rs")) {
                config.unsupported("Rust input (Wild's harness builds it with rustc and Wild)");
            }
            config.deps.push(dep);
        }
        "BsdArchive" | "FatArchive" | "FatArchive64" | "FatObject" | "FatObject64" | "FatDylib" | "FatDylib64" => {
            config.unsupported(format!("{directive} (archive format Wild's harness writes itself)"));
        }
        "Malfunction" => config.unsupported("Malfunction (Wild's injected-bug tests)"),
        "WildExtraLinkArgs" => {
            // Thread counts and output mapping do not change what a link
            // produces; other Wild-only arguments change what the test checks.
            let harmless = |word: &str| {
                word.starts_with("--threads=") || matches!(word, "--mmap-output-file" | "--no-mmap-output-file")
            };
            if !words(arg).all(|word| harmless(&word)) {
                config.unsupported(format!("WildExtraLinkArgs:{arg} (Wild-only options)"));
            }
        }
        "RequiresRustMusl" | "RequiresNightlyRustc" => config.unsupported("Rust toolchain requirement"),
        // Wild's harness wants glibc 2.42, whose backtrace() reads SFrame.
        "RequiresSFrameBacktrace" if parse_bool(arg)? => config.requires_glibc_version = Some("2.42".to_owned()),
        // Wild-harness checks the runner does not reproduce: Wild's own
        // output diff, Wild's diagnostics wording and Wild-only test modes.
        "DiffIgnore"
        | "DiffEnabled"
        | "DiffMatchAny"
        | "SecEquiv"
        | "ReferenceLinkers"
        | "Cross"
        | "SkipOverlapSegmentsCheck"
        | "ExpectWarning"
        | "ExpectWarningWild"
        | "ExpectMessage"
        | "TestUpdateInPlace"
        | "TestHardLinks"
        | "TestOnlyKeepDebug"
        | "TestRelinkAfterRun"
        | "DriverMode"
        | "RequiresGlibc"
        | "RequiresZstdCompression"
        | "RequiresSFrameBacktrace"
        | "ExpectProgramHeader"
        | "NoProgramHeader"
        | "ExpectSectionBytes"
        | "ExpectInstructions"
        | "ExpectEntry"
        | "ExpectLoadAlignment"
        | "ExpectComment"
        | "ExpectGdbIndexSymbol"
        | "ExpectGdbIndexCuCount"
        | "ExpectGdbIndexDistinctAddrCus"
        | "RelrCount"
        | "MaxFileSize"
        | "MaxThunks"
        | "AssertOutputFileMatches" => {}
        _ => return Err("unknown directive".to_owned()),
    }
    Ok(())
}

fn sym_expect(arg: &str) -> SymExpect {
    let (name, props) = arg.split_once(' ').unwrap_or((arg, ""));
    let props = props
        .split(',')
        .filter(|prop| !prop.trim().is_empty())
        .map(|prop| {
            let (key, value) = prop.split_once('=').unwrap_or((prop, ""));
            (key.trim().to_owned(), value.trim().trim_matches('"').to_owned())
        })
        .collect();
    SymExpect { name: name.to_owned(), props }
}

/// An input directive's `modifiers:` prefix and comma-separated `file[:args]` list.
fn dependency(config: &Config, directive: &str, arg: &str) -> Result<Dep, String> {
    let kind = match directive {
        "Object" => InputKind::Object,
        "Relocatable" => InputKind::Relocatable,
        "Archive" => InputKind::Archive,
        "ThinArchive" => InputKind::ThinArchive,
        "Shared" => InputKind::Shared,
        "LinkerScript" => InputKind::LinkerScript,
        _ => InputKind::AugmentLinkerScript,
    };
    let mut dep = Dep { kind, files: Vec::new(), template: None, output_path: None, auto_add: true };
    let mut files = arg;
    if ["template(", "as(", "noadd:", "noadd,"].iter().any(|prefix| arg.starts_with(prefix)) {
        let mut depth = 0;
        let mut separator = None;
        for (index, ch) in arg.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => depth -= 1,
                ':' if depth == 0 => {
                    separator = Some(index);
                    break;
                }
                _ => {}
            }
        }
        let separator = separator.ok_or("modifiers without `:`")?;
        let modifiers = &arg[..separator];
        files = &arg[separator + 1..];
        let mut parts = Vec::new();
        let (mut start, mut depth) = (0, 0);
        for (index, ch) in modifiers.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => depth -= 1,
                ',' if depth == 0 => {
                    parts.push(&modifiers[start..index]);
                    start = index + 1;
                }
                _ => {}
            }
        }
        parts.push(&modifiers[start..]);
        for part in parts {
            if let Some(template) = part.strip_prefix("template(").and_then(|rest| rest.strip_suffix(')')) {
                dep.template = Some(template.split(' ').map(str::to_owned).collect());
            } else if let Some(path) = part.strip_prefix("as(").and_then(|rest| rest.strip_suffix(')')) {
                dep.output_path = Some(PathBuf::from(path));
            } else if part == "noadd" {
                dep.auto_add = false;
            } else {
                return Err(format!("unknown modifier `{part}`"));
            }
        }
    }
    for file in files.split(',') {
        let (name, args) = file.split_once(':').unwrap_or((file, ""));
        dep.files.push(SourceFile { path: config.source_path(name), args: words(args).collect() });
    }
    Ok(dep)
}

/// The single configuration of a shared object's own source: the including
/// configuration with that source's directives applied.
pub fn shared_source_config(base: &Config, path: &Path) -> Result<Config, String> {
    let source = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut config = base.clone();
    for line in source.lines() {
        let Some(rest) = line.trim().strip_prefix("//#") else { continue };
        let (directive, arg) = rest.split_once(':').ok_or_else(|| format!("{}: no argument", path.display()))?;
        if matches!(directive, "Config" | "AbstractConfig") {
            return Err(format!("{}: a shared object's source has configs", path.display()));
        }
        apply(&mut config, directive, arg.trim()).map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(config)
}
