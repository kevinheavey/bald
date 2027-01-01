//! Reuse requires a complete retained-file hash after all metadata writes.
#![cfg(target_os = "linux")]
use bald_cache_output_identity::CacheOutputIdentity;
use bald_failure::Failure;
use bald_input_name::{change_time_ns, metadata_identity, timestamp_tick};
use std::fs::{File, Metadata};
use std::io::Read as _;
use std::os::unix::fs::{FileExt as _, MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};

pub const MIN_SIZE: u64 = 16 << 20;

pub fn supported(file: &File) -> bool {
    use nix::sys::statfs::{EXT4_SUPER_MAGIC, fstatfs};
    fstatfs(file).is_ok_and(|fs| fs.filesystem_type() == EXT4_SUPER_MAGIC)
        && file.metadata().is_ok_and(|md| precise(&md))
}
fn precise(md: &Metadata) -> bool {
    timestamp_tick(std::time::Duration::from_nanos(change_time_ns(md))).is_zero()
}
fn open(path: &Path) -> Option<File> {
    let file = File::options().read(true).custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK).open(path).ok()?;
    file.metadata().ok()?.is_file().then_some(file)
}
fn side(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}
fn cookie(md: &Metadata) -> [u8; 40] {
    let id = metadata_identity(md);
    let mut bytes = [0; 40];
    for (i, value) in [id.size, id.mtime_ns, id.inode, id.device, change_time_ns(md)].into_iter().enumerate() {
        bytes[i * 8..i * 8 + 8].copy_from_slice(&value.to_le_bytes());
    }
    bytes
}
fn source_matches(file: &File, expected: CacheOutputIdentity) -> bool {
    file.metadata().is_ok_and(|md| CacheOutputIdentity::of(&md, metadata_identity(&md)) == expected.with_digest(None))
}
fn read<const N: usize>(path: &Path) -> Option<[u8; N]> {
    let mut file = open(path)?;
    if file.metadata().ok()?.len() != N as u64 {
        return None;
    }
    let mut bytes = [0; N];
    file.read_exact(&mut bytes).ok()?;
    Some(bytes)
}
pub fn invalidate(kept: &Path) {
    let _ = std::fs::remove_file(side(kept, ".stamp"));
    let _ = std::fs::remove_file(side(kept, ".digest"));
}
pub fn forget(kept: &Path) {
    let _ = std::fs::remove_file(side(kept, ".digest"));
}

fn record(expected: CacheOutputIdentity) -> Option<[u8; 36]> {
    let digest = expected.digest()?;
    let at = digest.build_id_at()?;
    (at.checked_add(20)? <= expected.identity().size).then_some(())?;
    let mut bytes = [0; 36];
    bytes[..8].copy_from_slice(&expected.identity().size.to_le_bytes());
    bytes[8..16].copy_from_slice(&at.to_le_bytes());
    bytes[16..].copy_from_slice(&digest.bytes());
    Some(bytes)
}
/// A rejection hint only: a forged positive still requires the complete hash.
pub fn remember(output: &Path, kept: &Path, expected: CacheOutputIdentity) {
    let Some(bytes) = record(expected) else {
        return;
    };
    let Some(source) = open(output) else { return };
    let Some(snapshot) = open(kept) else { return };
    let Ok(md) = snapshot.metadata() else { return };
    if supported(&source)
        && supported(&snapshot)
        && source_matches(&source, expected)
        && md.len() == expected.identity().size
        && md.nlink() == 1
        && read::<40>(&side(kept, ".stamp")) == Some(cookie(&md))
    {
        let _ = bald_atomic_write::replace(&side(kept, ".digest"), &bytes);
    }
}
fn hash(
    par: &bald_par::Par,
    file: &File,
    len: u64,
    digest: bald_cache_output_identity::OutputDigest,
) -> Option<[u8; 20]> {
    let len = usize::try_from(len).ok()?;
    let at = usize::try_from(digest.build_id_at()?).ok()?;
    let end = at.checked_add(20)?;
    (end <= len).then_some(())?;
    bald_output_digest::digest_reading(par, len, at..end, |buffer, offset| {
        if file.read_exact_at(buffer, offset).is_err() {
            return false;
        }
        let offset = offset as usize;
        let (start, stop) = (at.max(offset), end.min(offset + buffer.len()));
        start >= stop || buffer[start - offset..stop - offset] == digest.bytes()[start - at..stop - at]
    })
}
pub fn refresh(par: &bald_par::Par, output: &Path, kept: &Path, expected: CacheOutputIdentity) -> bool {
    refresh_checked(par, output, kept, expected).is_ok()
}
fn refresh_checked(
    par: &bald_par::Par,
    output: &Path,
    kept: &Path,
    expected: CacheOutputIdentity,
) -> Result<(), Failure> {
    let digest = expected.digest().ok_or(Failure::Unproven)?;
    if read::<36>(&side(kept, ".digest")).ok_or(Failure::Unproven)? != record(expected).ok_or(Failure::Unproven)? {
        return Err(Failure::Unproven);
    }
    let source = open(output).ok_or(Failure::Io)?;
    let snapshot = open(kept).ok_or(Failure::Io)?;
    let before = source.metadata().map_err(|_| Failure::Io)?;
    let old = snapshot.metadata().map_err(|_| Failure::Io)?;
    if before.len() < MIN_SIZE
        || before.len() != old.len()
        || old.nlink() != 1
        || (before.dev(), before.ino()) == (old.dev(), old.ino())
        || !supported(&source)
        || !supported(&snapshot)
        || !source_matches(&source, expected)
        || read::<40>(&side(kept, ".stamp")).ok_or(Failure::Unproven)? != cookie(&old)
    {
        return Err(Failure::Unproven);
    }
    let mut descriptor = [0; 20];
    source.read_exact_at(&mut descriptor, digest.build_id_at().ok_or(Failure::Unproven)?).map_err(|_| Failure::Io)?;
    if descriptor != digest.bytes() {
        return Err(Failure::Unproven);
    }
    // Hints never certify equality. Invalidate before metadata writes,
    // then capture the identity that must remain stable through a complete hash.
    std::fs::remove_file(side(kept, ".stamp")).map_err(|_| Failure::Io)?;
    snapshot.set_permissions(before.permissions()).map_err(|_| Failure::Io)?;
    snapshot.set_modified(before.modified().map_err(|_| Failure::Unproven)?).map_err(|_| Failure::Io)?;
    let stable = snapshot.metadata().map_err(|_| Failure::Io)?;
    if !precise(&stable) || hash(par, &snapshot, before.len(), digest).ok_or(Failure::Unproven)? != digest.bytes() {
        return Err(Failure::Unproven);
    }
    seal(&source, &snapshot, expected, cookie(&stable), kept)?;
    Ok(())
}
fn seal(
    source: &File,
    snapshot: &File,
    expected: CacheOutputIdentity,
    stable: [u8; 40],
    kept: &Path,
) -> Result<(), Failure> {
    if !source_matches(source, expected)
        || cookie(&snapshot.metadata().map_err(|_| Failure::Io)?) != stable
        || cookie(&open(kept).ok_or(Failure::Io)?.metadata().map_err(|_| Failure::Io)?) != stable
    {
        return Err(Failure::Unproven);
    }
    // Seal the captured identity, never a fresh stat that could bless an edit.
    bald_atomic_write::replace(&side(kept, ".stamp"), &stable).map_err(|_| Failure::Io)
}

#[cfg(test)]
mod tests;
