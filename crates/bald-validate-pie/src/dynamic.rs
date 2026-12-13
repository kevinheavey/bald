//! Tie the bytes consumed by the loader to the sections inspected by the
//! checker. No symbol can be imported, exported or looked up in this profile.

use crate::generated;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, dynamic};
use object::elf;

const DT_RELRSZ: u32 = 35;
const DT_RELR: u32 = 36;
const DT_RELRENT: u32 = 37;

pub(super) struct Tables<'a> {
    pub rela: &'a [u8],
    pub relr: &'a [u8],
}

pub(super) fn check<'a>(image: &Elf<'a>) -> Result<Tables<'a>, ReadError> {
    let mut view = dynamic::read(image, generated)?;
    view.tags.require(elf::DT_FLAGS_1, u64::from(elf::DF_1_PIE))?;
    view.tags.require(elf::DT_DEBUG, 0)?;
    if view.symbols.size != 24 || view.strings.size != 1 {
        return Err(Unsupported("nonempty PIE dynamic symbol or string table".into()));
    }
    if let Some(hash) = view.sysv {
        // One bucket, one chain, neither points at a symbol.
        if hash.data != [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] {
            return Err("invalid empty SysV hash".into());
        }
    }
    if let Some(hash) = view.gnu {
        // One bucket starting at symbol 1, one empty bloom word, no chains.
        if hash.data.len() != 28
            || hash.data[..12] != [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
            || hash.data[12] >= 32
            || hash.data[13..] != [0; 15]
        {
            return Err("invalid empty GNU hash".into());
        }
    }
    let mut result = Tables { rela: &[], relr: &[] };
    if let Some(s) = view.section(b".rela.dyn") {
        // GNU ld retains an empty .rela.dyn with a null DT_RELA when all sites are packed.
        view.tags.require(elf::DT_RELA, if s.size == 0 { 0 } else { s.addr })?;
        view.tags.require(elf::DT_RELASZ, s.size)?;
        view.tags.require(elf::DT_RELAENT, 24)?;
        if view.tags.take(elf::DT_RELACOUNT).is_some_and(|count| count != s.size / 24) {
            return Err("incorrect DT_RELACOUNT".into());
        }
        result.rela = s.data;
    }
    result.relr = relr(&mut view)?;
    view.tags.finish()?;
    Ok(result)
}

pub(super) fn relr<'a>(view: &mut dynamic::Tables<'a>) -> Result<&'a [u8], ReadError> {
    if let Some(s) = view.section(b".relr.dyn") {
        view.tags.require(DT_RELR, s.addr)?;
        view.tags.require(DT_RELRSZ, s.size)?;
        view.tags.require(DT_RELRENT, 8)?;
        return Ok(s.data);
    }
    Ok(&[])
}
