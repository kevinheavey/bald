//! Build the LLVM adapter for the public linkers' default `lto` feature.
//! No SDK discovery or C++ compilation takes place with that feature disabled.
use anyhow::{Context, Result};
use bald_lto_build_lib::sdk;
#[cfg(feature = "lto")]
use bald_lto_build_lib::{build, cross, options::Options, verify};
use std::path::{Path, PathBuf};

fn run() -> Result<()> {
    for name in ["LLVM_CONFIG", "CXX", "PATH"] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    // The adapter sources belong to a build-dependency, so editing them reruns this.
    let out = PathBuf::from(std::env::var_os("OUT_DIR").context("Cargo did not set OUT_DIR")?);
    std::fs::write(out.join("sources.sha256"), bald_lto_build_lib::sources::fingerprint())?;
    embed(&out)
}

#[cfg(not(feature = "lto"))]
fn embed(out: &Path) -> Result<()> {
    std::fs::write(
        out.join("built.rs"),
        "const VERSION: &str = \"\";\nconst NAME: &str = \"\";\n\
         const LIBRARY: &str = \"\";\nconst HELPER: &[u8] = &[];\n",
    )?;
    Ok(())
}

#[cfg(feature = "lto")]
fn cross_tool(name: &str, target: &str) -> Result<std::ffi::OsString> {
    let scoped = format!("{name}_{}", target.replace('-', "_"));
    println!("cargo:rerun-if-env-changed={scoped}");
    let program = std::env::var_os(&scoped)
        .or_else(|| std::env::var_os(name))
        .with_context(|| format!("set {scoped} or {name} for {target}"))?;
    if Path::new(&program).is_file() {
        println!("cargo:rerun-if-changed={}", Path::new(&program).display());
    }
    Ok(program)
}

#[cfg(feature = "lto")]
fn embed(out: &Path) -> Result<()> {
    let target = std::env::var("TARGET")?;
    let os = std::env::var("CARGO_CFG_TARGET_OS")?;
    let (program, cxx, cross) = if target == std::env::var("HOST")? {
        (sdk::find()?, std::env::var_os("CXX"), None)
    } else {
        let machine = cross::Target::new(
            &os,
            &std::env::var("CARGO_CFG_TARGET_ARCH")?,
            &std::env::var("CARGO_CFG_TARGET_ENDIAN")?,
        )?;
        (cross_tool("LLVM_CONFIG", &target)?, Some(cross_tool("CXX", &target)?), Some(machine))
    };
    let library = sdk::library_for(&program, &os)?;
    if let Some(machine) = &cross {
        machine.library(&library)?;
    }
    println!("cargo:rerun-if-changed={}", library.display());
    for directory in ["--includedir", "--libdir"] {
        println!("cargo:rerun-if-changed={}", sdk::query(&program, &[directory])?);
    }
    let options = Options {
        llvm_config: program,
        cxx,
        output: None,
        install_dir: Some(out.to_owned()),
        bundle_dir: None,
        sources: None,
        quiet: false,
    };
    // Cargo runs this script in a dedicated process; LLVM globals stay here.
    let built = build::helper_for(&options, cross.as_ref().map(|_| os.as_str()), |path, version, bindir| {
        if let Some(machine) = &cross {
            return machine.helper(path);
        }
        verify::check(path, version, bindir)?;
        verify::pair(path, &library)
    })?;
    // A cross SDK lives on the build machine. Use target-side discovery.
    let library = if cross.is_some() { "" } else { library.to_str().context("SDK library path is not UTF-8")? };
    let name =
        built.path.file_name().context("helper has no filename")?.to_str().context("helper filename is not UTF-8")?;
    let source = format!(
        "const VERSION: &str = {:?};\nconst NAME: &str = {name:?};\n\
         const LIBRARY: &str = {library:?};\n\
         const HELPER: &[u8] = include_bytes!(concat!(env!(\"OUT_DIR\"), \"/{name}\"));\n",
        built.version,
    );
    std::fs::write(out.join("built.rs"), source)?;
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        if error.is::<sdk::MissingSdk>() {
            eprintln!("error: {error}");
        } else {
            eprintln!("error: cannot build Bald's LLVM LTO helper: {error:#}");
        }
        if std::env::var_os("TARGET") != std::env::var_os("HOST") {
            eprintln!(
                "Cross builds require a host-runnable LLVM_CONFIG for the target shared LLVM SDK and a target CXX compiler. To build without LTO, pass --no-default-features."
            );
        } else {
            eprintln!("\n{}", sdk::prerequisites());
        }
        std::process::exit(1);
    }
}
