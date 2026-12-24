//! Loading facts that section/body patching cannot update. Keep these
//! separate from symbol selection so unrelated unselected definitions can
//! still change without discarding an incremental patch.
use bald_binary_read::{pod, read_u32_le, slice};
use bald_input_fingerprint::probe_hash;
use bald_macho_types::{LC_LINKER_OPTION, LC_SEGMENT_64, MachHeader64};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loading {
    pub(crate) fingerprint: u64,
    pub objc: bool,
    pub autolink: bool,
    /// Whether `-ObjC` loads an archive member like this one that nothing
    /// refers to: it defines a class or category, or holds Swift code. Any
    /// Objective-C file has an `__objc_imageinfo`, so `objc` does not say.
    pub forced: bool,
}

impl Loading {
    pub const UNKNOWN: Self = Self { fingerprint: 0, objc: true, autolink: true, forced: true };

    /// Read only the bounded load commands, without parsing body bytes,
    /// relocations or symbols. Section geometry is not a loading dependency.
    pub fn of(data: &[u8]) -> Option<Self> {
        let header: MachHeader64 = pod(data, 0)?;
        if bald_macho_dylib_interface::is_dylib(data) {
            let fingerprint = bald_macho_dylib_interface::hash(data)?;
            return Some(Self { fingerprint, objc: false, autolink: false, forced: false });
        }
        let mut fingerprint = probe_hash(data.get(4..12)?);
        let mut objc = false;
        let mut autolink = false;
        let mut forced = false;
        for (_, command, bytes) in bald_macho_read::command_iter(data, &header).ok()? {
            match command.cmd {
                LC_LINKER_OPTION => {
                    autolink = true;
                    fingerprint = (fingerprint.rotate_left(27) ^ probe_hash(bytes)).wrapping_mul(0x0000_0100_0000_01B3);
                }
                LC_SEGMENT_64 => {
                    let count = read_u32_le(bytes, 64)? as usize;
                    let sections = slice(bytes, 72, count.checked_mul(80)?)?;
                    for section in sections.as_chunks::<80>().0 {
                        let name = section[..16].split(|&byte| byte == 0).next()?;
                        objc |= name.starts_with(b"__objc_") || name == b"__cfstring";
                        forced |= matches!(name, b"__objc_classlist" | b"__objc_catlist" | b"__objc_stublist")
                            || (name.starts_with(b"__swift") && section[16..].starts_with(b"__TEXT\0"));
                    }
                }
                _ => {}
            }
        }
        Some(Self { fingerprint, objc, autolink, forced })
    }

    /// Whether a loose object, which is linked whatever it defines, loads
    /// the same way as `recorded`.
    pub fn same_loose(self, recorded: Self) -> bool {
        Self { forced: recorded.forced, ..self } == recorded
    }
}
