//! Internal build and packaging tool for Bald's in-process LLVM helper.
//! External use is unsupported; this CLI will break.

mod target;
use anyhow::{Context, Result, ensure};
use bald_lto_build_lib::options::{Action, Options};
use bald_lto_build_lib::{build, bundle, verify};
use std::path::Path;

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "--verify") {
        ensure!(args.len() == 4, "--verify requires LIBRARY VERSION SDK_BIN");
        return verify::check(
            Path::new(&args[1]),
            args[2].to_str().context("LLVM version is not UTF-8")?,
            Path::new(&args[3]),
        );
    }
    if args.len() == 1 && matches!(args[0].to_str(), Some("--version" | "-V")) {
        println!("bald-lto-build {}", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    match Options::parse(args)? {
        Action::Help => println!(
            "Build the in-process LLVM helper against a shared LLVM SDK.\n\
             Usage: bald-lto-build [OPTIONS]\n\n\
             --target TRIPLE     Build for a Rust target triple (default: native)\n\
             --llvm-config PATH  SDK configuration tool (default: llvm-config)\n\
             --cxx PATH          C++ compiler (default: SDK's clang++)\n\
             --output PATH       Exact helper path (default: target/ci-test/{}bald-lto{})\n\
             --install-dir DIR   Install a versioned helper; excludes --output\n\
             --bundle-dir DIR    Add an offline release helper to a catalog\n\
             --runtime-image PATH  Target libLLVM for a cross --bundle-dir build\n\
             -h, --help          Show this help\n\
             -V, --version       Show the version\n\n\
             Cross builds require --llvm-config and --cxx or the corresponding LLVM_CONFIG\n\
             and CXX environment variables. Target-specific variables take precedence over\n\
             unqualified variables, e.g. CXX_aarch64_unknown_linux_gnu.\n\n\
             Bald finds a helper installed beside it: --install-dir \"$(dirname \"$(command -v bald)\")\"",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX,
        ),
        Action::Build { mut options, target, runtime_image } => {
            let cross = match target {
                Some(name) => target::Target::select(&mut options, &name)?,
                None => None,
            };
            ensure!(cross.is_some() || runtime_image.is_none(), "--runtime-image is only for cross builds");
            let check = |path: &Path, version: &str, bindir: &Path| {
                if let Some(target) = &cross {
                    return target.machine.helper(path);
                }
                // Release the DLL before publication and isolate LLVM globals.
                let status = std::process::Command::new(std::env::current_exe()?)
                    .arg("--verify")
                    .arg(path)
                    .arg(version)
                    .arg(bindir)
                    .status()
                    .context("cannot run the helper verification process")?;
                ensure!(status.success(), "LLVM helper verification failed ({status})");
                Ok(())
            };
            let output = if let Some(root) = &options.bundle_dir {
                let runtime = cross.as_ref().map(|t| t.runtime(&options, runtime_image.as_deref())).transpose()?;
                bundle::install(&options, root, runtime, check)?
            } else {
                build::helper_for(&options, cross.as_ref().map(|t| t.os.as_str()), check)?
            };
            println!("{}: LLVM {} shared helper", output.path.display(), output.version);
        }
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("bald-lto-build: {error:#}");
        std::process::exit(1);
    }
}
