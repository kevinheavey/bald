//! Stock Rattle can link directly to the GNU C runtime on this target.
//! Resolve default ELF symbol versions. Names alone cannot make data,
//! non-default compatibility versions or library-private symbols usable.
use super::*;
use object::{Architecture, Object, ObjectKind, ObjectSymbol, elf, read::elf::ElfFile64};
use std::process::Command;

pub(crate) struct Runtime {
    pub sha256: String,
    symbols: BTreeMap<String, Value>,
}
impl Runtime {
    pub fn load() -> Result<Self> {
        let output = Command::new("cc").arg("-print-file-name=libc.so.6").output()?;
        ensure!(output.status.success(), "cannot locate C runtime");
        let name = String::from_utf8(output.stdout)?;
        let path = Path::new(name.trim());
        ensure!(path.is_absolute(), "unknown C runtime path");
        Self::parse(&fs::read(path)?)
    }

    fn parse(bytes: &[u8]) -> Result<Self> {
        let image = ElfFile64::<object::LittleEndian>::parse(bytes)?;
        ensure!(
            image.kind() == ObjectKind::Dynamic && image.architecture() == Architecture::X86_64,
            "expected an x86-64 C runtime"
        );
        let endian = image.endian();
        let versions = image.elf_section_table().versions(endian, bytes)?.context("missing GNU symbol versions")?;
        let mut symbols = BTreeMap::new();
        for entry in image.dynamic_symbols() {
            let index = versions.version_index(endian, entry.index());
            let raw = entry.elf_symbol();
            if entry.is_undefined()
                || index.is_hidden()
                || raw.st_visibility() != elf::STV_DEFAULT
                || !matches!(raw.st_bind(), elf::STB_GLOBAL | elf::STB_WEAK)
                || !matches!(raw.st_type(), elf::STT_FUNC | elf::STT_GNU_IFUNC)
            {
                continue;
            }
            let Some(info) = versions.version(index)? else { continue };
            let version = std::str::from_utf8(info.name())?;
            if !version
                .strip_prefix("GLIBC_")
                .is_some_and(|v| v.split('.').all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())))
            {
                continue;
            }
            let name = entry.name()?;
            let detail = json!({"version":version,"ifunc":raw.st_type()==elf::STT_GNU_IFUNC,"weak":entry.is_weak()});
            ensure!(symbols.insert(name.to_owned(), detail).is_none(), "ambiguous C export {name}");
        }
        ensure!(!symbols.is_empty(), "no public GNU C functions");
        Ok(Self { sha256: digest_bytes(bytes), symbols })
    }

    pub fn symbol(&self, name: &str) -> Result<&Value> {
        self.symbols.get(name).with_context(|| format!("no public default GNU C function {name}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_public_versioned_runtime_functions() -> Result<()> {
        let runtime = Runtime::load()?;
        let exported = runtime.symbol("memchr")?;
        assert!(exported["version"].as_str().unwrap().starts_with("GLIBC_"));
        assert!(runtime.symbol("environ").is_err());
        assert!(runtime.symbol("__bald_no_such_function").is_err());
        assert!(runtime.symbol("memchr@GLIBC_2.2.5").is_err());
        assert!(Runtime::parse(b"\x7fELF").is_err());
        Ok(())
    }
}
