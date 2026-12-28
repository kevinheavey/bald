//! Resolve the target without requiring rustc or running a foreign library.
use anyhow::{Context, Result, bail, ensure};
use bald_lto_build_lib::{cross, options::Options, sdk};
use std::path::{Path, PathBuf};
use target_lexicon::{Architecture, BinaryFormat, Endianness, OperatingSystem, Triple};

pub struct Target {
    pub os: String,
    pub machine: cross::Target,
}

impl Target {
    fn parse(name: &str) -> Result<Option<Self>> {
        let triple: Triple = name.parse().map_err(|e| anyhow::anyhow!("invalid --target {name}: {e}"))?;
        if triple == target_lexicon::HOST {
            return Ok(None);
        }
        let os = triple.operating_system;
        let os = if matches!(os, OperatingSystem::Darwin(_) | OperatingSystem::MacOSX(_)) {
            "macos".to_owned()
        } else if os == OperatingSystem::Windows {
            "windows".to_owned()
        } else {
            ensure!(
                triple.binary_format == BinaryFormat::Elf
                    && !matches!(os, OperatingSystem::Unknown | OperatingSystem::None_),
                "unsupported LLVM helper target {name}"
            );
            os.to_string()
        };
        let arch = triple.architecture;
        let spelling = arch.into_str();
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "only aliases need normalization before Target::new validates the architecture"
        )]
        let arch_name = match arch {
            Architecture::X86_32(_) => "x86",
            Architecture::X86_64h => "x86_64",
            Architecture::Aarch64(_) => "aarch64",
            Architecture::Arm(_) => "arm",
            Architecture::Riscv32(_) => "riscv32",
            Architecture::Riscv64(_) => "riscv64",
            Architecture::Mips32(_) => "mips",
            Architecture::Mips64(_) => "mips64",
            Architecture::Powerpc64le => "powerpc64",
            _ => &spelling,
        };
        let endian = match arch.endianness() {
            Ok(Endianness::Little) => "little",
            Ok(Endianness::Big) => "big",
            Err(()) => bail!("unknown byte order for {name}"),
        };
        let machine = cross::Target::new(&os, arch_name, endian)?;
        Ok(Some(Self { os, machine }))
    }

    pub fn select(options: &mut Options, name: &str) -> Result<Option<Self>> {
        let Some(target) = Self::parse(name)? else {
            if options.llvm_config.is_empty() {
                options.llvm_config = "llvm-config".into();
            }
            return Ok(None);
        };
        if options.llvm_config.is_empty() {
            options.llvm_config =
                cross::tool("LLVM_CONFIG", name, |_| {}).context("supply --llvm-config for the target SDK")?;
        }
        if options.cxx.is_none() {
            options.cxx = Some(cross::tool("CXX", name, |_| {}).context("supply --cxx for the target compiler")?);
        }
        let library = sdk::library_for(&options.llvm_config, &target.os)?;
        target.machine.library(&library)?;
        Ok(Some(target))
    }

    pub fn runtime(
        &self,
        options: &Options,
        explicit: Option<&Path>,
    ) -> Result<bald_lto_build_lib::bundle::CrossRuntime<'_>> {
        let path = if let Some(path) = explicit {
            path.to_owned()
        } else {
            self.sdk_image(options).context("cannot locate target libLLVM; supply --runtime-image PATH")?
        };
        let hash = self.machine.runtime_hash(&path)?;
        Ok(bald_lto_build_lib::bundle::CrossRuntime { os: &self.os, hash })
    }

    fn sdk_image(&self, options: &Options) -> Result<PathBuf> {
        let query = |args: &[&str]| sdk::query(&options.llvm_config, args);
        if self.os == "windows" {
            // llvm-config may report an import library instead of the DLL.
            let bin = PathBuf::from(query(&["--bindir"])?);
            let version = query(&["--version"])?;
            let major = version.split('.').next().unwrap();
            for name in
                [format!("libLLVM-{major}.dll"), format!("LLVM-{major}.dll"), "libLLVM.dll".into(), "LLVM.dll".into()]
            {
                let path = bin.join(name);
                if path.is_file() {
                    return Ok(path);
                }
            }
            bail!("missing LLVM DLL in {}", bin.display());
        }
        let names = query(&["--libnames", "--link-shared", "lto", "all-targets"])?;
        let mut files = names.split_whitespace();
        let name = files.next().context("llvm-config reported no shared library")?;
        ensure!(files.next().is_none(), "llvm-config reported multiple libraries: {names}");
        let path = PathBuf::from(query(&["--libdir"])?).join(name);
        ensure!(path.is_file(), "missing {}", path.display());
        Ok(path)
    }
}
