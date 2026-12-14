//! Compare an already verified executable's named function requirements
//! with one proposed versioned provider. This is a direct interface check.
//! Runtime interposition and ABI compatibility of function bodies are separate.
use crate::{Header, Le, malformed};
use bald_validate_elf::ReadError;
use bald_validate_elf::ReadError::Unsupported;
use object::elf;
use object::read::SymbolIndex;
use object::read::elf::FileHeader;

#[derive(Debug, Eq, PartialEq)]
pub struct Requirement<'a> {
    pub name: &'a [u8],
    pub version: &'a [u8],
    /// The matching definition in the new library, or None if missing.
    pub definition: Option<usize>,
}

/// The client retains its original link-time proof. Never relink its
/// inputs against the replacement to infer what the old image needs.
pub fn functions<'a>(client: &'a [u8], replacement: &[u8]) -> Result<Vec<Requirement<'a>>, ReadError> {
    let library = crate::read(replacement)?;
    if !library.exports().iter().any(|e| e.version.is_some()) {
        return Err(Unsupported("replacement without versioned definitions".into()));
    }
    let sections = Header::parse(client).and_then(|h| h.sections(Le, client)).map_err(malformed)?;
    let symbols = sections.symbols(Le, client, elf::SHT_DYNSYM).map_err(malformed)?;
    let versions = sections
        .versions(Le, client)
        .map_err(malformed)?
        .ok_or_else(|| Unsupported("client without version requirements".into()))?;
    let mut result = Vec::new();
    for (row, symbol) in symbols.iter().enumerate().skip(1) {
        let index = versions.version_index(Le, SymbolIndex(row));
        let Some(version) = versions.version(index).map_err(malformed)? else { continue };
        if version.file() != Some(library.soname()) {
            continue;
        }
        if (symbol.st_shndx.get(Le), symbol.st_bind(), symbol.st_type())
            != (elf::SHN_UNDEF, elf::STB_GLOBAL, elf::STT_FUNC)
            || version.hash() == 0
        {
            return Err(Unsupported("expected strong named versioned function imports".into()));
        }
        let name = symbols.symbol_name(Le, symbol).map_err(malformed)?;
        let definition =
            library.lookup(name, Some(version.name())).filter(|e| e.symbol.kind == elf::STT_FUNC).map(|e| e.row);
        result.push(Requirement { name, version: version.name(), definition });
    }
    if result.is_empty() {
        return Err(Unsupported("no named requirements for the replacement SONAME".into()));
    }
    Ok(result)
}
