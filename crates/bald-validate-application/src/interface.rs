//! Compatibility of the imports of a verified dynamic executable with one
//! replacement. This checks ELF names, classes and storage, not calling
//! conventions, object layouts, the execution of a resolver or interposition.
use bald_validate_provider::read;
use object::LittleEndian as Le;
use object::elf;
use object::read::SymbolIndex;
use object::read::elf::FileHeader;
use serde::Serialize;

struct Import {
    name: Vec<u8>,
    version: Option<Vec<u8>>,
    kind: u8,
    size: u64,
    optional: bool,
}

pub struct Requirements {
    soname: Vec<u8>,
    imports: Vec<Import>,
}

#[derive(Debug, Serialize)]
pub struct Issue {
    pub name: Vec<u8>,
    pub version: Option<Vec<u8>>,
    pub reason: &'static str,
}

// Freeze the requirement from the original provider. Undefined object and
// TLS imports in the executable itself often have size zero. A COPY symbol
// can already have storage allocated in the executable.
pub fn requirements(client: &[u8], providers: &[&[u8]], original: usize) -> Result<Requirements, String> {
    let providers = providers.iter().map(|p| read(p).map_err(|e| e.to_string())).collect::<Result<Vec<_>, _>>()?;
    let library = providers.get(original).ok_or("missing link-time provider")?;
    let soname = library.soname().to_vec();
    let header = elf::FileHeader64::<Le>::parse(client).map_err(|e| e.to_string())?;
    let sections = header.sections(Le, client).map_err(|e| e.to_string())?;
    let symbols = sections.symbols(Le, client, elf::SHT_DYNSYM).map_err(|e| e.to_string())?;
    let versions = sections.versions(Le, client).map_err(|e| e.to_string())?;
    let mut imports = Vec::new();
    for (row, s) in symbols.iter().enumerate().skip(1) {
        let name = symbols.symbol_name(Le, s).map_err(|e| e.to_string())?;
        let version = versions
            .as_ref()
            .map(|table| table.version(table.version_index(Le, SymbolIndex(row))))
            .transpose()
            .map_err(|e| e.to_string())?
            .flatten();
        let version = if let Some(v) = version {
            if v.file() != Some(&soname) {
                continue;
            }
            if v.hash() == 0 {
                return Err("ambiguous version with zero hash".into());
            }
            Some(v.name())
        } else {
            if library.lookup(name, None).is_none() {
                continue;
            }
            if s.st_shndx.get(Le) != elf::SHN_UNDEF
                || providers.iter().enumerate().any(|(i, p)| i != original && p.lookup(name, None).is_some())
            {
                return Err("ambiguous unversioned provider".into());
            }
            None
        };
        let old = library.lookup(name, version).ok_or("unmet link-time requirement")?.symbol;
        if !matches!(s.st_bind(), elf::STB_GLOBAL | elf::STB_WEAK)
            || !matches!(old.kind, elf::STT_FUNC | elf::STT_OBJECT | elf::STT_TLS)
            || old.kind != s.st_type()
            || old.kind != elf::STT_FUNC && old.size == 0
            || s.st_shndx.get(Le) != elf::SHN_UNDEF && (old.kind != elf::STT_OBJECT || old.size != s.st_size.get(Le))
        {
            return Err("unsupported import type, binding or storage".into());
        }
        imports.push(Import {
            name: name.to_vec(),
            version: version.map(<[u8]>::to_vec),
            kind: old.kind,
            size: old.size,
            optional: s.st_bind() == elf::STB_WEAK && s.st_shndx.get(Le) == elf::SHN_UNDEF,
        });
    }
    if imports.is_empty() {
        return Err("no requirements for the replacement SONAME".into());
    }
    Ok(Requirements { soname, imports })
}

impl Requirements {
    pub fn required(&self) -> usize {
        self.imports.iter().filter(|i| !i.optional).count()
    }

    pub fn compare(&self, replacement: &[u8]) -> Result<(Vec<Issue>, usize), String> {
        let library = read(replacement).map_err(|e| e.to_string())?;
        if library.soname() != self.soname {
            return Err("different provider SONAME".into());
        }
        let mut issues = Vec::new();
        let mut optional_missing = 0;
        for import in &self.imports {
            let reason = match library.lookup(&import.name, import.version.as_deref()) {
                // A weak import may be absent while its version name is
                // still a required VERNEED. Do not waive the latter.
                None if import.optional
                    && import
                        .version
                        .as_deref()
                        .is_none_or(|v| library.exports().iter().any(|e| e.version == Some(v))) =>
                {
                    optional_missing += 1;
                    continue;
                }
                None => "missing definition",
                Some(e) if e.symbol.kind != import.kind => "changed symbol type",
                Some(e) if import.kind != elf::STT_FUNC && e.symbol.size != import.size => "changed storage size",
                Some(_) => continue,
            };
            issues.push(Issue { name: import.name.clone(), version: import.version.clone(), reason });
        }
        Ok((issues, optional_missing))
    }
}
