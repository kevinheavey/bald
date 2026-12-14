//! Check the requested Bald ELF build ID against the final file bytes.
//! This attests to the note and its contents, not to the underlying link.
#![forbid(unsafe_code)]

mod content;

use bald_validate_elf::{Elf, ReadError};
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

impl BuildId {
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
        let mut segments = elf.segments.iter().filter(|p| {
            p.kind == 4 && p.align == 4 && !abi.is_some_and(|s| s.offset == p.offset && p.filesz == s.size)
        });
        let len = match self.0 {
            Style::None if sections.next().is_none() && segments.next().is_none() => return Ok(()),
            Style::None => return Err("unexpected build ID note".into()),
            Style::Content(n) | Style::Literal(_, n) => n,
            Style::Sha256 => 32,
            Style::Uuid => 16,
        };
        let s = sections.next().ok_or("missing .note.gnu.build-id")?;
        let p = segments.next().ok_or("missing build ID PT_NOTE")?;
        let mut expected = (4, s.offset, s.addr, s.size, s.size);
        // An LLD client can place a 32-byte Linux ABI note immediately
        // before the build ID in the same PT_NOTE. Admit no padding.
        if let Some(a) = abi
            && a.offset == p.offset
            && a.size == 32
            && bald_validate_elf::dynamic::is_client(elf)
            && s.offset.checked_sub(a.offset) == Some(32)
            && s.addr.checked_sub(a.addr) == Some(32)
        {
            let size = s.size.checked_add(32).ok_or("note size overflow")?;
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
                let mut hash = Sha256::new();
                hash.update(&image[..offset + 16]);
                hash.update([0; 32]);
                hash.update(&image[offset + 16 + len..]);
                descriptor == &hash.finalize()[..]
            }
            Style::Content(_) => descriptor == &content::digest(image, offset + 16..offset + 16 + len)[..len],
        };
        if !valid {
            return Err("build ID descriptor does not match the request and image".into());
        }
        Ok(())
    }
}
