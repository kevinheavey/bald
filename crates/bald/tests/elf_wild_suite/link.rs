//! Builds a configuration's inputs and links them the way Wild's harness
//! does, with GNU ld 2.44 or with Bald running as `ld.bfd`.

use crate::directives::{Config, Dep, Driver, INPUT, InputKind, Mode, OUT_DIR, SourceFile, shared_source_config};
use std::collections::HashMap;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Linker {
    Gnu,
    Bald,
    Lld,
}

pub struct Tools {
    /// GNU ld 2.44 as `ld.bfd`, alone in its directory for `gcc -B`.
    pub gnu: PathBuf,
    /// Bald as `ld.bfd`, alone in its directory.
    pub bald: PathBuf,
    pub lld: PathBuf,
    /// A program that `dlopen`s argv[1] and exits with what argv[2] returns.
    pub dlopen_runner: PathBuf,
}

impl Tools {
    fn path(&self, linker: Linker) -> &Path {
        match linker {
            Linker::Gnu => &self.gnu,
            Linker::Bald => &self.bald,
            Linker::Lld => &self.lld,
        }
    }
}

/// Why a configuration could not be built: the host's tools failed (not a
/// linker's doing), or a linker rejected an intermediate link.
pub enum BuildError {
    Host(String),
    Link(String),
}

/// Objects compiled once per configuration and shared by both links.
pub struct ObjectCache {
    dir: PathBuf,
    built: bald_par::Mutex<HashMap<Vec<String>, PathBuf>>,
}

impl ObjectCache {
    pub fn new(dir: PathBuf) -> Self {
        std::fs::create_dir_all(&dir).unwrap();
        Self { dir, built: bald_par::Mutex::new(HashMap::new()) }
    }
}

#[derive(Clone)]
struct Input {
    path: PathBuf,
    prefix: Option<&'static str>,
    template: Option<Vec<String>>,
    auto_add: bool,
}

impl Input {
    fn new(path: PathBuf) -> Self {
        Self { path, prefix: None, template: None, auto_add: true }
    }
}

struct Built {
    path: PathBuf,
    inputs: Vec<Input>,
}

pub struct Linked {
    pub output: PathBuf,
    /// The final link's command line and stderr, when it failed.
    pub failure: Option<String>,
}

pub struct Build<'a> {
    pub config: &'a Config,
    pub linker: Linker,
    pub out_dir: PathBuf,
    pub tools: &'a Tools,
    pub cache: &'a ObjectCache,
}

fn expand(text: &str, out_dir: &Path) -> String {
    text.replace(OUT_DIR, &out_dir.display().to_string())
}

pub fn describe(command: &Command) -> String {
    let mut words = vec![command.get_program().to_string_lossy().into_owned()];
    words.extend(command.get_args().map(|arg| arg.to_string_lossy().into_owned()));
    words.join(" ")
}

impl Build<'_> {
    fn expand_all(&self, args: &[String]) -> Vec<String> {
        args.iter().map(|arg| expand(arg, &self.out_dir)).collect()
    }

    /// Link the configuration's primary source and inputs.
    pub fn link(&self) -> Result<Linked, BuildError> {
        std::fs::create_dir_all(&self.out_dir).map_err(|error| BuildError::Host(error.to_string()))?;
        let primary = self.config.src_dir.join(primary_name(self.config));
        let primary = SourceFile { path: primary, args: Vec::new() };
        let primary =
            Dep { kind: InputKind::Object, files: vec![primary], template: None, output_path: None, auto_add: true };
        let mut inputs = vec![self.input(&primary, self.config)?];
        for dep in &self.config.deps {
            inputs.push(self.input(dep, self.config)?);
        }
        let args = self.config.link_args.clone();
        let output = output_path(&self.expand_all(&args))
            .map(|path| self.out_dir.join(path))
            .unwrap_or_else(|| self.out_dir.join(format!("{}.out", primary_name(self.config))));
        let mut command = self.command(self.linker, &inputs, &output, &args);
        let result = command.output().map_err(|error| BuildError::Host(format!("{}: {error}", describe(&command))))?;
        let failure = (!result.status.success())
            .then(|| format!("{}\n{}", describe(&command), String::from_utf8_lossy(&result.stderr).trim_end()));
        Ok(Linked { output, failure })
    }

    fn command(&self, linker: Linker, inputs: &[Input], output: &Path, args: &[String]) -> Command {
        let config = self.config;
        let args = self.expand_all(args);
        let mut command;
        match &config.driver {
            Driver::Compiler(driver) => {
                command = Command::new(driver);
                let ld = self.tools.path(linker);
                if driver.starts_with("clang") {
                    command.arg(format!("--ld-path={}", ld.display()));
                } else if linker == Linker::Lld {
                    command.arg("-fuse-ld=lld");
                } else {
                    command.arg("-B").arg(ld.parent().unwrap()).arg("-fuse-ld=bfd");
                }
                command.args(&args);
            }
            Driver::Direct(mode) => {
                command = Command::new(self.tools.path(linker));
                match mode {
                    Mode::Dynamic => {
                        command.args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]);
                    }
                    Mode::Static => {
                        command.arg("-static");
                    }
                    Mode::Unspecified => {}
                }
                if !args.iter().any(|arg| arg == "-r") {
                    command.arg("--gc-sections");
                }
                command.args(&args);
            }
        }
        if !args.iter().any(|arg| arg == "-o") {
            command.arg("-o").arg(output);
        }
        if config.auto_add {
            for input in inputs.iter().filter(|input| input.auto_add) {
                command.args(input.prefix);
                match &input.template {
                    Some(template) => {
                        let path = input.path.display().to_string();
                        command.args(template.iter().map(|arg| expand(arg, &self.out_dir).replace(INPUT, &path)));
                    }
                    None => {
                        command.arg(&input.path);
                    }
                }
            }
        }
        command.args(self.expand_all(&config.post_link_args));
        command.envs(config.env.iter().map(|(name, value)| (name, value)));
        command.current_dir(&self.out_dir);
        command
    }

    fn input(&self, dep: &Dep, config: &Config) -> Result<Input, BuildError> {
        if let [file] = dep.files.as_slice()
            && file.path.extension().is_some_and(|ext| ext == "a")
        {
            return Ok(Input {
                template: dep.template.clone(),
                auto_add: dep.auto_add,
                ..Input::new(file.path.clone())
            });
        }
        let mut config = config.clone();
        config.deps.clear();
        let objects =
            dep.files.iter().map(|file| self.object(file, &config, dep.kind)).collect::<Result<Vec<_>, _>>()?;
        let first = &dep.files[0].path;
        let stem = first.file_stem().unwrap().to_string_lossy().into_owned();
        let named = |default: String| {
            dep.output_path.as_ref().map_or_else(|| self.out_dir.join(default), |path| self.out_dir.join(path))
        };
        let path = match dep.kind {
            InputKind::Archive | InputKind::ThinArchive => {
                let archive = named(format!("{stem}.a"));
                self.archive(&archive, &objects, dep.kind == InputKind::ThinArchive, &config)?;
                archive
            }
            InputKind::Object => objects[0].path.clone(),
            InputKind::LinkerScript | InputKind::AugmentLinkerScript => objects[0].path.clone(),
            InputKind::Shared | InputKind::Relocatable => {
                let linker = match config.so_single_linker.as_deref() {
                    None => self.linker,
                    Some("wild") => Linker::Bald,
                    Some("ld") => Linker::Gnu,
                    Some("lld") => Linker::Lld,
                    Some(other) => return Err(BuildError::Host(format!("unknown SoSingleLinker {other}"))),
                };
                let (flag, extension) = if dep.kind == InputKind::Shared { ("-shared", "so") } else { ("-r", "o") };
                let name = objects[0].path.file_name().unwrap().to_string_lossy();
                let file = name.strip_suffix(".o").unwrap_or(&name);
                let output = named(format!("{file}.lib.{extension}"));
                if let Some(parent) = output.parent() {
                    std::fs::create_dir_all(parent).map_err(|error| BuildError::Host(error.to_string()))?;
                }
                let inputs: Vec<Input> = objects
                    .iter()
                    .flat_map(|object| {
                        std::iter::once(Input::new(object.path.clone())).chain(object.inputs.iter().cloned())
                    })
                    .collect();
                let mut args = config.link_args.clone();
                args.extend(config.link_so_args.iter().cloned());
                args.push(flag.to_owned());
                let mut command = self.command(linker, &inputs, &output, &args);
                let result = command.output().map_err(|error| BuildError::Host(error.to_string()))?;
                if !result.status.success() {
                    return Err(BuildError::Link(format!(
                        "{}\n{}",
                        describe(&command),
                        String::from_utf8_lossy(&result.stderr).trim_end()
                    )));
                }
                output
            }
        };
        let prefix = (dep.kind == InputKind::LinkerScript).then_some("-T");
        Ok(Input { path, prefix, template: dep.template.clone(), auto_add: dep.auto_add })
    }

    fn archive(&self, archive: &Path, objects: &[Built], thin: bool, config: &Config) -> Result<(), BuildError> {
        let gcc_driver = matches!(&config.driver, Driver::Compiler(driver) if driver.starts_with("g"));
        let mut command = Command::new(if config.requires_linker_plugin && gcc_driver { "gcc-ar" } else { "ar" });
        command.arg("cr");
        let dir = archive.parent().unwrap();
        std::fs::create_dir_all(dir).map_err(|error| BuildError::Host(error.to_string()))?;
        let _ = std::fs::remove_file(archive);
        if thin {
            // Member paths relative to the archive, as Wild's harness writes them.
            command.arg("--thin").current_dir(dir).arg(archive.strip_prefix(dir).unwrap());
            command.args(objects.iter().map(|object| object.path.strip_prefix(dir).unwrap_or(&object.path)));
        } else {
            command.arg(archive).args(objects.iter().map(|object| &object.path));
        }
        host(&mut command).map(drop)
    }

    /// One source built for an input of kind `kind`, with the inputs a
    /// shared object's own directives add.
    fn object(&self, file: &SourceFile, config: &Config, kind: InputKind) -> Result<Built, BuildError> {
        let src = &file.path;
        if matches!(kind, InputKind::LinkerScript | InputKind::AugmentLinkerScript) {
            let text = std::fs::read_to_string(src)
                .map_err(|error| BuildError::Host(format!("{}: {error}", src.display())))?;
            if !text.contains(OUT_DIR) {
                return Ok(Built { path: src.clone(), inputs: Vec::new() });
            }
            let path = self.out_dir.join(src.file_name().unwrap());
            std::fs::write(&path, expand(&text, &self.out_dir)).map_err(|error| BuildError::Host(error.to_string()))?;
            return Ok(Built { path, inputs: Vec::new() });
        }
        let config = if kind == InputKind::Shared {
            shared_source_config(config, src).map_err(BuildError::Host)?
        } else {
            config.clone()
        };
        let inputs = config.deps.iter().map(|dep| self.input(dep, &config)).collect::<Result<Vec<_>, _>>()?;
        let extension = src.extension().unwrap_or_default().to_string_lossy();
        let cpp = extension == "cc";
        let compiler = match (config.compiler.as_str(), cpp) {
            (_, _) if extension == "o" => return Ok(Built { path: src.clone(), inputs }),
            ("gcc" | "g++", false) => "gcc",
            ("gcc" | "g++", true) => "g++",
            ("clang" | "clang++", false) => "clang",
            ("clang" | "clang++", true) => "clang++",
            (other, _) => return Err(BuildError::Host(format!("unknown compiler {other}"))),
        };
        let mut args = vec![compiler.to_owned(), "-Werror=attributes".to_owned()];
        args.extend(config.variant.iter().map(|variant| format!("-DVARIANT={variant}")));
        args.extend(["-c".to_owned(), src.display().to_string()]);
        let extra = if kind == InputKind::Shared { &config.comp_so_args } else { &config.comp_args };
        args.extend(self.expand_all(extra));
        args.extend(self.expand_all(&file.args));
        let cached = self.compile(args)?;
        let path = self.out_dir.join(format!("{}.o", src.file_name().unwrap().to_string_lossy()));
        let _ = std::fs::remove_file(&path);
        std::fs::hard_link(&cached, &path)
            .map_err(|error| BuildError::Host(format!("link {}: {error}", path.display())))?;
        Ok(Built { path, inputs })
    }

    fn compile(&self, args: Vec<String>) -> Result<PathBuf, BuildError> {
        let dir = &self.cache.dir;
        self.cache.built.with(|built| {
            if let Some(path) = built.get(&args) {
                return Ok(path.clone());
            }
            let path = dir.join(format!("{}.o", built.len()));
            let mut command = Command::new(&args[0]);
            command.args(&args[1..]).arg("-o").arg(&path).current_dir(dir);
            host(&mut command)?;
            built.insert(args, path.clone());
            Ok(path)
        })
    }
}

/// Run a host tool (compiler, archiver) that must succeed.
fn host(command: &mut Command) -> Result<Output, BuildError> {
    let output = command.output().map_err(|error| BuildError::Host(format!("{}: {error}", describe(command))))?;
    if output.status.success() {
        return Ok(output);
    }
    Err(BuildError::Host(format!("{}\n{}", describe(command), String::from_utf8_lossy(&output.stderr).trim_end())))
}

pub fn primary_name(config: &Config) -> String {
    ["c", "cc", "s"]
        .iter()
        .map(|ext| format!("{}.{ext}", config.test))
        .find(|name| config.src_dir.join(name).exists())
        .unwrap_or_else(|| format!("{}.c", config.test))
}

fn output_path(args: &[String]) -> Option<PathBuf> {
    args.iter().position(|arg| arg == "-o").and_then(|at| args.get(at + 1)).map(PathBuf::from)
}

/// How a program run ended: its exit code (none when a signal ended it)
/// and its output.
pub struct Ran {
    pub code: Option<i32>,
    pub output: String,
}

/// Run `program` (via `runner` when given) for at most ten seconds.
pub fn run(program: &Path, runner: Option<(&Path, &str)>) -> Result<Ran, String> {
    let mut command = match runner {
        Some((runner, symbol)) => {
            let mut command = Command::new(runner);
            command.arg(program).arg(symbol);
            command
        }
        None => Command::new(program),
    };
    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    // A just-written executable can be busy while another thread's child
    // still holds it open.
    let start = Instant::now();
    let mut child = loop {
        match command.spawn() {
            Ok(child) => break child,
            Err(error) if error.raw_os_error() == Some(26) && start.elapsed() < Duration::from_secs(10) => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(error) => return Err(format!("cannot start {}: {error}", program.display())),
        }
    };
    let pipes: [Box<dyn Read + Send>; 2] =
        [Box::new(child.stdout.take().unwrap()), Box::new(child.stderr.take().unwrap())];
    std::thread::scope(|scope| {
        let readers = pipes.map(|mut pipe| {
            scope.spawn(move || {
                let mut text = Vec::new();
                let _ = pipe.read_to_end(&mut text);
                text
            })
        });
        let deadline = Instant::now() + Duration::from_secs(10);
        let status = loop {
            match child.try_wait().map_err(|error| error.to_string())? {
                Some(status) => break status,
                None if Instant::now() > deadline => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err("still running after 10 s".to_owned());
                }
                None => std::thread::sleep(Duration::from_millis(2)),
            }
        };
        let output: Vec<u8> = readers.into_iter().flat_map(|reader| reader.join().unwrap()).collect();
        Ok(Ran { code: status.code(), output: String::from_utf8_lossy(&output).trim_end().to_owned() })
    })
}
