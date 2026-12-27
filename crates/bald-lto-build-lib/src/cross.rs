//! Inspect foreign shared libraries without loading them into Cargo's build script.
//! Compiler::open checks the version, ABI and LLVM runtime identity on the target.
use anyhow::{Context, Result, bail, ensure};
use object::read::macho::{FatArch, FatArch32, FatArch64, MachOFatFile};
use object::{Architecture, BinaryFormat, FileKind, Object, ObjectKind};
use std::{ffi::CStr, path::Path};

pub struct Target {
    format: BinaryFormat,
    arch: Architecture,
    little: bool,
}

impl Target {
    pub fn new(os: &str, arch: &str, endian: &str) -> Result<Self> {
        let format = match os {
            "windows" => BinaryFormat::Pe,
            "macos" => BinaryFormat::MachO,
            _ => BinaryFormat::Elf,
        };
        let arch = match arch {
            "x86_64" => Architecture::X86_64,
            "x86" => Architecture::I386,
            "aarch64" => Architecture::Aarch64,
            "arm" => Architecture::Arm,
            "riscv64" => Architecture::Riscv64,
            "riscv32" => Architecture::Riscv32,
            "loongarch64" => Architecture::LoongArch64,
            "powerpc" => Architecture::PowerPc,
            "powerpc64" => Architecture::PowerPc64,
            "s390x" => Architecture::S390x,
            "sparc64" => Architecture::Sparc64,
            "mips" => Architecture::Mips,
            "mips64" => Architecture::Mips64,
            _ => bail!("unsupported LLVM helper target architecture {arch}"),
        };
        Ok(Self { format, arch, little: endian == "little" })
    }

    pub fn library(&self, path: &Path) -> Result<()> {
        self.check(path, &[c"lto_get_version"]).with_context(|| format!("checking target libLTO {}", path.display()))
    }

    pub fn helper(&self, path: &Path) -> Result<()> {
        let mut names = vec![c"bald_lto_version", c"bald_lto_abi_version", c"bald_llvm_lookup_intrinsic"];
        names.extend_from_slice(crate::verify::REQUIRED);
        self.check(path, &names).with_context(|| format!("checking target helper {}", path.display()))
    }

    fn slice<'a, A: FatArch>(&self, bytes: &'a [u8]) -> Result<&'a [u8]> {
        let universal = MachOFatFile::<A>::parse(bytes)?;
        let arch = universal
            .arches()
            .iter()
            .find(|a| a.architecture() == self.arch)
            .with_context(|| format!("no {:?} slice in universal library", self.arch))?;
        Ok(arch.data(bytes)?)
    }

    fn check(&self, path: &Path, names: &[&CStr]) -> Result<()> {
        let bytes = std::fs::read(path)?;
        let kind = FileKind::parse(&*bytes)?;
        let data = if kind == FileKind::MachOFat32 {
            self.slice::<FatArch32>(&bytes)?
        } else if kind == FileKind::MachOFat64 {
            self.slice::<FatArch64>(&bytes)?
        } else {
            bytes.as_slice()
        };
        let file = object::File::parse(data)?;
        ensure!(
            file.kind() == ObjectKind::Dynamic
                && file.format() == self.format
                && file.architecture() == self.arch
                && file.is_little_endian() == self.little,
            "expected a {}-endian {:?} {:?} shared library, got {:?} {:?} {:?} {:?}",
            if self.little { "little" } else { "big" },
            self.arch,
            self.format,
            file.endianness(),
            file.architecture(),
            file.format(),
            file.kind()
        );
        let exports = file.exports()?;
        for name in names {
            let found = exports.iter().any(|export| {
                let raw = export.name();
                let symbol = if self.format == BinaryFormat::MachO { raw.strip_prefix(b"_") } else { Some(raw) };
                symbol == Some(name.to_bytes())
            });
            ensure!(found, "missing export {name:?}");
        }
        Ok(())
    }
}
