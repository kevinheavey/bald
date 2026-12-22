//! Check the requested Bald ELF build ID against the final file bytes.
//! This attests to the note and its contents, not to the underlying link.
#![forbid(unsafe_code)]

mod content;

use bald_validate_elf::{
    Elf, ReadError, Section,
    properties::{CRASHPAD, TOOLKIT},
};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Style {
    #[default]
    None,
    Content(usize),
    Sha256,
    Uuid,
    Literal([u8; 32], usize),
}

/// SHA-256 of a file of up to 1 MiB; of a longer one, SHA-256 of the digests
/// of its 1 MiB pieces followed by its length as eight little-endian bytes.
fn sha256(file: &[u8]) -> Vec<u8> {
    const PIECE: usize = 1 << 20;
    if file.len() <= PIECE {
        return Sha256::digest(file).to_vec();
    }
    let mut root = Sha256::new();
    for piece in file.chunks(PIECE) {
        root.update(Sha256::digest(piece));
    }
    root.update((file.len() as u64).to_le_bytes());
    root.finalize().to_vec()
}

/// The disabled default or an explicit build ID request.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BuildId(Style);

impl std::str::FromStr for BuildId {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, String> {
        let style = match name {
            "none" => Style::None,
            "sha1" | "tree" => Style::Content(20),
            "uuid" => Style::Uuid,
            "md5" => Style::Content(16),
            "fast" => Style::Content(8),
            "sha256" => Style::Sha256,
            _ => {
                // Both personalities accept unseparated whole words. Keep
                // odd nibbles, delimiters and short final words out of scope.
                let Some(hex) = name.strip_prefix("0x") else { return Err(format!("build ID style {name:?}")) };
                if hex.is_empty()
                    || hex.len() > 64
                    || !hex.len().is_multiple_of(8)
                    || !hex.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err("expected 1 to 8 whole words of build ID hex".into());
                }
                let mut bytes = [0; 32];
                for (i, start) in (0..hex.len()).step_by(2).enumerate() {
                    bytes[i] = u8::from_str_radix(&hex[start..start + 2], 16).map_err(|_| "invalid build ID hex")?;
                }
                Style::Literal(bytes, hex.len() / 2)
            }
        };
        Ok(Self(style))
    }
}

fn toolkit_note(s: &Section<'_>) -> bool {
    (s.kind, s.flags, s.align, s.link, s.info, s.entsize, s.size) == (7, 2, 4, 0, 0, 0, 36)
        && s.data.len() == 36
        && &s.data[..20] == b"\x08\0\0\0\x0f\0\0\0\x01\0\0\0mzbldid\0"
        && s.data[20..34].iter().all(u8::is_ascii_digit)
        && s.data[34..] == [0; 2]
}

fn crashpad(s: &Section<'_>) -> bool {
    (s.kind, s.flags, s.align, s.link, s.info, s.entsize, s.size) == (7, 2, 4, 0, 0, 0, 32)
        && s.data.len() == 32
        && &s.data[..24] == b"\x09\0\0\0\x08\0\0\0INFOCrashpad\0\0\0\0"
}

impl BuildId {
    /// Toolkit timestamps are literal. Crashpad notes contain one PC64
    /// field whose target the placement and relocation passes prove.
    pub fn check_link(self, objects: &[Elf<'_>], elf: &Elf<'_>, image: &[u8]) -> Result<(), ReadError> {
        let mut found = false;
        let mut toolkit = None;
        for obj in objects {
            for (i, s) in obj.sections.iter().enumerate() {
                if s.name == TOOLKIT
                    && (toolkit.replace(s.data).is_some()
                        || !toolkit_note(s)
                        || obj.relas.iter().any(|r| r.section == i))
                {
                    return Err(ReadError::Unsupported("expected one literal toolkit timestamp".into()));
                }
                if s.name != CRASHPAD {
                    continue;
                }
                let mut fields = obj.relas.iter().filter(|r| r.section == i);
                if found
                    || !crashpad(s)
                    || s.data[24..] != [0; 8]
                    || !fields.next().is_some_and(|r| (r.kind, r.offset, r.addend) == (24, 24, 0))
                    || fields.next().is_some()
                {
                    return Err(ReadError::Unsupported("expected one Crashpad note with a PC64 descriptor".into()));
                }
                found = true;
            }
        }
        if toolkit != elf.sections.iter().find(|s| s.name == TOOLKIT).map(|s| s.data) {
            return Err("missing, altered or unexpected toolkit timestamp".into());
        }
        if found != elf.sections.iter().any(|s| s.name == CRASHPAD) {
            return Err("missing or unexpected Crashpad note".into());
        }
        self.check(elf, image)
    }

    /// The linker draws an opaque 16-byte identifier. No content digest
    /// or RFC version bits are promised for this style.
    pub fn is_uuid(self) -> bool {
        self.0 == Style::Uuid
    }

    /// Check the build ID PT_NOTE. The properties checker verifies the
    /// GNU property and Linux ABI note segments.
    pub fn check(self, elf: &Elf<'_>, image: &[u8]) -> Result<(), ReadError> {
        let mut sections = elf.sections.iter().filter(|s| s.name == b".note.gnu.build-id");
        let abi = elf.sections.iter().find(|s| s.name == b".note.ABI-tag");
        let mut crash = elf.sections.iter().filter(|s| s.name == CRASHPAD);
        let prefix = if let Some(s) = crash.next() {
            if !crashpad(s)
                || crash.next().is_some()
                || self.0 == Style::None
                || !bald_validate_elf::dynamic::is_client(elf)
                || !abi.is_some_and(|a| {
                    s.addr.checked_sub(a.addr) == Some(32) && s.offset.checked_sub(a.offset) == Some(32)
                })
            {
                return Err("invalid Crashpad note or note order".into());
            }
            64
        } else {
            32
        };
        let mut toolkit = elf.sections.iter().filter(|s| s.name == TOOLKIT);
        let mut segments = elf.segments.iter().filter(|p| {
            p.kind == 4 && p.align == 4 && !abi.is_some_and(|s| s.offset == p.offset && p.filesz == s.size)
        });
        let len = match self.0 {
            Style::None if sections.next().is_none() && segments.next().is_none() && toolkit.next().is_none() => {
                return Ok(());
            }
            Style::None => return Err("unexpected build ID note".into()),
            Style::Content(n) | Style::Literal(_, n) => n,
            Style::Sha256 => 32,
            Style::Uuid => 16,
        };
        let s = sections.next().ok_or("missing .note.gnu.build-id")?;
        let p = segments.next().ok_or("missing build ID PT_NOTE")?;
        let mut expected = (4, s.offset, s.addr, s.size, s.size);
        // A hosted LLD executable can combine the ABI tag, optional
        // Crashpad record and build ID in one gapless PT_NOTE.
        if let Some(a) = abi
            && a.offset == p.offset
            && a.size == 32
            && bald_validate_elf::dynamic::is_client(elf)
            && s.offset.checked_sub(a.offset) == Some(prefix)
            && s.addr.checked_sub(a.addr) == Some(prefix)
        {
            let size = s.size.checked_add(prefix).ok_or("note size overflow")?;
            expected = (4, a.offset, a.addr, size, size);
        } else if prefix == 64 {
            return Err("noncontiguous Crashpad and build ID notes".into());
        }
        // LLD can combine a Mozilla toolkit build timestamp with the
        // GNU build ID. Ordinary placement proves the former's input
        // bytes. Also require the exact wire record and a gapless pair.
        if let Some(a) = toolkit.next() {
            if toolkit.next().is_some()
                || abi.is_some()
                || elf.kind != 3
                || bald_validate_elf::dynamic::is_client(elf)
                || !toolkit_note(a)
                || s.offset.checked_sub(a.offset) != Some(a.size)
                || s.addr.checked_sub(a.addr) != Some(a.size)
            {
                return Err("invalid toolkit build ID or note order".into());
            }
            let size = s.size.checked_add(a.size).ok_or("note size overflow")?;
            expected = (4, a.offset, a.addr, size, size);
        }
        if sections.next().is_some()
            || segments.next().is_some()
            || (s.kind, s.flags, s.align, s.link, s.info, s.entsize) != (7, 2, 4, 0, 0, 0)
            || s.addr % 4 != 0
            || s.offset % 4 != 0
            || s.size != (16 + len) as u64
            || (p.flags, p.offset, p.vaddr, p.filesz, p.memsz) != expected
        {
            return Err("invalid build ID section or PT_NOTE".into());
        }
        let offset = usize::try_from(s.offset).map_err(|_| "invalid build ID offset")?;
        let data = image.get(offset..).and_then(|b| b.get(..16 + len)).ok_or("truncated build ID note")?;
        if data != s.data
            || data[..4] != 4u32.to_le_bytes()
            || data[4..8] != (len as u32).to_le_bytes()
            || data[8..12] != 3u32.to_le_bytes()
            || &data[12..16] != b"GNU\0"
        {
            return Err("invalid NT_GNU_BUILD_ID record".into());
        }
        let descriptor = &data[16..];
        let valid = match self.0 {
            Style::None => false,
            Style::Uuid => true,
            Style::Literal(bytes, len) => descriptor == &bytes[..len],
            // Cover the whole image, including non-allocated sections
            // and gaps. Mask only the existing descriptor.
            Style::Sha256 => {
                let mut masked = image.to_vec();
                masked[offset + 16..offset + 16 + len].fill(0);
                descriptor == &sha256(&masked)[..]
            }
            Style::Content(_) => descriptor == &content::digest(image, offset + 16..offset + 16 + len)[..len],
        };
        if !valid {
            return Err("build ID descriptor does not match the request and image".into());
        }
        Ok(())
    }
}
