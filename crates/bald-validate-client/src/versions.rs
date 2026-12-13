//! Convert verified client demands into the expected version requirements.
use crate::Dependency;
use crate::providers::Imports;
use bald_validate_dispatch::versions::{self, Version, Versions};
use bald_validate_elf::{ReadError, dynamic};
use object::elf;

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
