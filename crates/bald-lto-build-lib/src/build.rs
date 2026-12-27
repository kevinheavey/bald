use crate::options::Options;
use anyhow::{Context, Result, ensure};
use std::{
    path::{Path, PathBuf},
    process::Command,
};

pub struct Built {
    pub path: PathBuf,
    pub version: String,
}

struct Sdk<'a>(&'a Options);

impl Sdk<'_> {
    fn config(&self, args: &[&str]) -> Result<String> {
        let output = Command::new(&self.0.llvm_config)
            .args(args)
            .output()
            .with_context(|| format!("cannot run {:?}", self.0.llvm_config))?;
        ensure!(
            output.status.success(),
            "{:?} {} failed: {}",
            self.0.llvm_config,
            args.join(" "),
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(String::from_utf8(output.stdout)?.trim().to_owned())
    }
}

pub(crate) fn helper_name(cross_os: Option<&str>, major: Option<u32>) -> String {
    let (prefix, suffix) = match cross_os {
        None => (std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX),
        Some("windows") => ("", ".dll"),
        Some("macos") => ("lib", ".dylib"),
        Some(_) => ("lib", ".so"),
    };
    match major {
        Some(major) => format!("{prefix}bald-lto-{major}{suffix}"),
        None => format!("{prefix}bald-lto{suffix}"),
    }
}

pub fn helper(options: &Options, verify: impl FnOnce(&Path, &str, &Path) -> Result<()>) -> Result<Built> {
    helper_for(options, None, verify)
}

/// Cross compilers are explicitly selected by the caller and already
/// configured for the target, including any sysroot and linker arguments.
pub fn helper_for(
    options: &Options,
    cross_os: Option<&str>,
    verify: impl FnOnce(&Path, &str, &Path) -> Result<()>,
) -> Result<Built> {
    let os = cross_os.unwrap_or(std::env::consts::OS);
    let sdk = Sdk(options);
    let version = sdk.config(&["--version"])?;
    let major: u32 =
        version.split('.').next().context("missing LLVM version")?.parse().context("invalid LLVM major version")?;
    ensure!(
        sdk.config(&["--shared-mode", "lto", "all-targets"])? == "shared",
        "the helper must share the LLVM runtime with libLTO; use a shared LLVM SDK"
    );
    let name = helper_name(cross_os, Some(major));
    let output = match &options.install_dir {
        Some(dir) => dir.join(&name),
        None => {
            options.output.clone().unwrap_or_else(|| PathBuf::from("target/ci-test").join(helper_name(cross_os, None)))
        }
    };
    let output = std::path::absolute(output)?;
    let parent = output.parent().context("helper output has no parent directory")?;
    std::fs::create_dir_all(parent)?;
    let output = if output.exists() {
        output.canonicalize()?
    } else {
        parent.canonicalize()?.join(output.file_name().context("helper output has no file name")?)
    };
    let temporary_dir = tempfile::Builder::new().prefix(".bald-lto-build-").tempdir_in(output.parent().unwrap())?;
    let temporary = temporary_dir.path().join(&name);
    let bindir = PathBuf::from(sdk.config(&["--bindir"])?);
    let compiler =
        options.cxx.clone().unwrap_or_else(|| bindir.join(format!("clang++{}", std::env::consts::EXE_SUFFIX)).into());
    let sources = match &options.sources {
        Some(sources) => sources.clone(),
        None => {
            let sources = temporary_dir.path().join("adapter");
            crate::sources::write(&sources)?;
            sources
        }
    };
    // llvm-config mixes compile and link flags, so each step takes them all.
    let flags = crate::flags::compiler(&options.llvm_config, cross_os.is_some())?;
    let compiler = compiler.as_os_str();
    // Inputs precede the flags: a linker searches llvm-config's libraries
    // (static ones on Alpine) only for symbols that earlier inputs need.
    let base = |inputs: &[std::ffi::OsString]| {
        let mut command = Command::new(compiler);
        command.args(inputs).args(&flags).args(["-std=c++17", "-O2", "-Wno-unused-command-line-argument"]);
        if os != "windows" {
            command.arg("-fPIC");
        }
        command
    };
    // Compile the translation units side by side: the helper build sits on
    // the critical path of a clean workspace build.
    let objects = ["main", "metadata"].map(|unit| temporary_dir.path().join(format!("{unit}.o")));
    std::thread::scope(|scope| {
        let jobs = ["main.cpp", "metadata.cpp"].iter().zip(&objects).map(|(source, object)| {
            let mut command = base(&[crate::flags::path(&sources.join(source)).into()]);
            command.arg("-c");
            command.arg("-o").arg(crate::flags::path(object));
            scope.spawn(move || run(command, compiler, options.quiet))
        });
        jobs.collect::<Vec<_>>().into_iter().try_for_each(|job| job.join().expect("compiler job panicked"))
    })?;
    let inputs: Vec<std::ffi::OsString> = objects.iter().map(|object| crate::flags::path(object).into()).collect();
    let mut command = base(&inputs);
    if os == "macos" {
        command.arg("-dynamiclib").arg(format!("-Wl,-install_name,@rpath/{name}"));
    } else {
        command.arg("-shared");
    }
    command.arg("-o").arg(crate::flags::path(&temporary));
    run(command, compiler, options.quiet)?;
    verify(&temporary, &version, &bindir)?;
    std::fs::rename(&temporary, &output).with_context(|| format!("cannot install {}", output.display()))?;
    Ok(Built { path: output, version })
}

fn run(mut command: Command, compiler: &std::ffi::OsStr, quiet: bool) -> Result<()> {
    let (status, diagnostics) = if quiet {
        let result = command.output();
        let result = result.with_context(|| format!("cannot run C++ compiler {compiler:?}"))?;
        let text = String::from_utf8_lossy(&result.stderr).into_owned();
        (result.status, text)
    } else {
        let status = command.status();
        let status = status.with_context(|| format!("cannot run C++ compiler {compiler:?}"))?;
        (status, String::new())
    };
    ensure!(
        status.success(),
        "C++ compiler {compiler:?} failed ({status}){}{diagnostics}",
        if diagnostics.is_empty() { "" } else { ":\n" }
    );
    Ok(())
}
