//! Convert verified client demands into the expected version requirements.
use crate::Dependency;
use crate::providers::Imports;
use bald_validate_dispatch::versions::{self, Version, Versions};
use bald_validate_elf::{ReadError, dynamic};
use object::elf;

/// Packed glibc links require an ABI version even though no imported
/// symbol refers to it. Require the exact version marker in the frozen
/// provider, not a string found in the candidate executable.
pub(super) fn relr_requirement(
    libraries: &[Dependency<'_>],
    needed: &[usize],
) -> Result<Option<Version<'static>>, ReadError> {
    const ABI: &[u8] = b"GLIBC_ABI_DT_RELR";
    let Some(&index) = needed.iter().find(|&&i| libraries[i].library.soname() == b"libc.so.6") else {
        return Ok(None);
    };
    let marker = libraries[index].library.lookup(ABI, Some(ABI));
    if !marker.is_some_and(|e| {
        let s = e.symbol;
        e.default
            && (s.bind, s.kind, s.vis, s.section, s.value, s.size)
                == (elf::STB_GLOBAL, elf::STT_OBJECT, elf::STV_DEFAULT, usize::from(elf::SHN_ABS), 0, 0)
    }) {
        return Err(ReadError::Unsupported("libc without a GLIBC_ABI_DT_RELR provider marker".into()));
    }
    Ok(Some((index, ABI)))
}

pub(super) fn read<'a>(
    view: &mut dynamic::Tables<'a>,
    libraries: &[Dependency<'_>],
    imports: &Imports<'_>,
    abi: Option<Version<'_>>,
    lld: bool,
) -> Result<Versions<'a>, ReadError> {
    let needs = imports.iter().filter_map(|(&(_, version), d)| version.map(|v| (v, d.info >> 4 == elf::STB_WEAK)));
    versions::read(
        view,
        |soname| libraries.iter().position(|d| d.library.soname() == soname),
        needs.chain(abi.map(|v| (v, false))),
        lld,
        0,
    )
}
