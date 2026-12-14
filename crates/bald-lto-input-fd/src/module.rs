//! A plugin's display name is independent of the bytes it must read.
use std::fs::{File, Metadata};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::fd::OwnedFd;

include!("backing.rs");

impl Module<'_> {
    /// GCC later reopens its input by name. Write it exactly once and
    /// hand the same open file to the claim hook.
    pub fn stage(&mut self, path: &Path) -> std::io::Result<()> {
        use std::io::{Seek, Write};
        let mut file = File::options().read(true).write(true).create_new(true).open(path)?;
        file.write_all(self.bytes)?;
        file.rewind()?;
        self.file = Some((file, path.to_owned()));
        Ok(())
    }

    pub fn path(&self) -> Option<&Path> {
        self.file.as_ref().map(|(_, path)| path.as_path())
    }
}

fn matches_bytes(file: &File, bytes: &[u8]) -> bool {
    use std::io::{Read, Seek};
    let mut file = file;
    let mut buf = [0; 8192];
    let same = bytes.chunks(buf.len()).all(|part| {
        let buffer = &mut buf[..part.len()];
        file.read_exact(buffer).is_ok() && buffer == part
    });
    same && file.rewind().is_ok()
}

#[cfg(unix)]
fn generation(file: &File) -> Option<(bald_input_name::MetadataIdentity, u64)> {
    let meta = file.metadata().ok()?;
    Some((bald_input_name::metadata_identity(&meta), bald_input_name::change_time_ns(&meta)))
}
