use anyhow::{Context, Result, bail, ensure};
use std::{ffi::OsString, path::PathBuf};

pub struct Options {
    pub llvm_config: OsString,
    pub cxx: Option<OsString>,
    pub output: Option<PathBuf>,
    pub install_dir: Option<PathBuf>,
    /// Publish a helper-only catalog for an installed Bald release.
    pub bundle_dir: Option<PathBuf>,
    /// A directory of helper sources; `None` writes out the ones carried in
    /// this program, so an installed tool needs no source checkout.
    pub sources: Option<PathBuf>,
    /// Keep the compiler's output for the error instead of passing it on.
    pub quiet: bool,
}

pub enum Action {
    Help,
    Build { options: Box<Options>, target: Option<String>, runtime_image: Option<PathBuf> },
}

impl Options {
    pub fn parse(args: Vec<OsString>) -> Result<Action> {
        let mut target = None;
        let mut runtime_image = None;
        let mut options = Self {
            llvm_config: OsString::new(),
            cxx: None,
            output: None,
            install_dir: None,
            bundle_dir: None,
            sources: None,
            quiet: false,
        };
        let mut args = args.into_iter();
        while let Some(argument) = args.next() {
            let text = argument.to_str().context("option name is not UTF-8")?;
            if matches!(text, "-h" | "--help") {
                return Ok(Action::Help);
            }
            let (name, inline) =
                text.split_once('=').map_or((text, None), |(name, value)| (name, Some(OsString::from(value))));
            ensure!(
                matches!(
                    name,
                    "--target"
                        | "--runtime-image"
                        | "--llvm-config"
                        | "--cxx"
                        | "--output"
                        | "--install-dir"
                        | "--bundle-dir"
                ),
                "unknown option {name}"
            );
            let value = inline.or_else(|| args.next()).with_context(|| format!("{name} requires a value"))?;
            ensure!(!value.is_empty(), "{name} requires a value");
            match name {
                "--target" => {
                    ensure!(target.is_none(), "--target given more than once");
                    target = Some(value.into_string().map_err(|_| anyhow::anyhow!("--target must be UTF-8"))?);
                }
                "--runtime-image" => runtime_image = Some(value.into()),
                "--llvm-config" => options.llvm_config = value,
                "--cxx" => options.cxx = Some(value),
                "--output" => options.output = Some(value.into()),
                "--install-dir" => options.install_dir = Some(value.into()),
                "--bundle-dir" => options.bundle_dir = Some(value.into()),
                _ => bail!("unknown option {name}"),
            }
        }
        ensure!(
            [options.output.is_some(), options.install_dir.is_some(), options.bundle_dir.is_some()]
                .into_iter()
                .filter(|selected| *selected)
                .count()
                <= 1,
            "--output, --install-dir and --bundle-dir are mutually exclusive"
        );
        ensure!(
            runtime_image.is_none() || (target.is_some() && options.bundle_dir.is_some()),
            "--runtime-image requires --target and --bundle-dir"
        );
        if target.is_none() && options.llvm_config.is_empty() {
            options.llvm_config = "llvm-config".into();
        }
        Ok(Action::Build { options: Box::new(options), target, runtime_image })
    }
}
