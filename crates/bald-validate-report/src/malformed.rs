//! Diagnose operand indices even when selection fails before returning any
//! objects. An archive is an operand, never a malformed ELF header.
use bald_validate_elf::{ReadError, parse};
use object::read::archive::ArchiveFile;
use std::sync::Arc;

pub(super) fn foreign(b: &[u8]) -> bool {
    b.starts_with(b"BC\xc0\xde") || b.starts_with(&[0xde, 0xc0, 0x17, 0x0b]) || b.starts_with(b"\x7fELF\x01")
}

fn object(b: &[u8]) -> bool {
    !foreign(b) && matches!(parse(b), Err(ReadError::Malformed(_)))
}

pub fn operand(bytes: &[u8], thin: &[Arc<[u8]>]) -> bool {
    if !bytes.starts_with(b"!<arch>\n") && !bytes.starts_with(b"!<thin>\n") {
        return object(bytes);
    }
    let Ok(archive) = ArchiveFile::parse(bytes) else { return true };
    for (index, item) in archive.members().enumerate() {
        let Ok(member) = item else { return true };
        let data = if member.is_thin() {
            let Some(data) = thin.get(index) else { continue };
            data.as_ref()
        } else {
            let Ok(data) = member.data(bytes) else { return true };
            data
        };
        if data.starts_with(b"\x7fELF") && object(data) {
            return true;
        }
    }
    false
}
