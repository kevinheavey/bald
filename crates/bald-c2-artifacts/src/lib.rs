//! Checksummed, replaceable cache entries for trusted MSVC build directories.
pub mod link_log;
pub mod profile;
#[cfg(unix)]
pub mod wine;
use bald_failure::Failure;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;
type Key = [u8; 16];
const SELECTION: &[u8; 8] = b"BC2SEL02";
pub const INDEX: &[u8; 8] = b"BC2IDX02";

pub struct Artifact {
    pub path: PathBuf,
    pub magic: &'static [u8; 8],
    pub key: Key,
}

impl Artifact {
    pub fn selection(path: PathBuf, key: Key) -> Self {
        Self { path, magic: SELECTION, key }
    }

    fn checksum(&self, body: &[u8]) -> Key {
        let mut hash = XxHash3_128::new();
        hash.write(self.magic);
        hash.write(&self.key);
        hash.write(body);
        hash.finish_128().to_le_bytes()
    }

    pub fn read(&self) -> Option<Vec<u8>> {
        let meta = fs::symlink_metadata(&self.path).ok()?;
        if !meta.is_file() || meta.len() > u64::from(u32::MAX) {
            return None;
        }
        let mut file = fs::File::open(&self.path).ok()?;
        let mut header = [0; 40];
        file.read_exact(&mut header).ok()?;
        if &header[..8] != self.magic || header[8..24] != self.key {
            return None;
        }
        let mut body = Vec::new();
        file.read_to_end(&mut body).ok()?;
        (header[24..] == self.checksum(&body)).then_some(body)
    }

    pub fn save(&self, output: &Path, data: &[u8]) -> Result<(), Failure> {
        let path = &self.path;
        let exists = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                fs::File::open(path).map_err(|_| Failure::Io)?.read_exact(&mut magic).map_err(|_| Failure::Io)?;
                if &magic != self.magic
                    && !(self.magic == INDEX && &magic == b"BC2IDX01")
                    && !(self.magic == SELECTION && &magic == b"BC2SEL01")
                {
                    return Err(Failure::Malformed);
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            _ => return Err(Failure::Io),
        };
        if !exists {
            bald_default_cache::prepare_cache_directory(path, output);
        }
        let mut temp =
            tempfile::NamedTempFile::new_in(path.parent().ok_or(Failure::Unproven)?).map_err(|_| Failure::Io)?;
        temp.write_all(self.magic).map_err(|_| Failure::Io)?;
        temp.write_all(&self.key).map_err(|_| Failure::Io)?;
        temp.write_all(&self.checksum(data)).map_err(|_| Failure::Io)?;
        temp.write_all(data).map_err(|_| Failure::Io)?;
        if exists {
            temp.persist(path).map_err(|_| Failure::Io)?;
        } else {
            temp.persist_noclobber(path).map_err(|_| Failure::Io)?;
        }
        Ok(())
    }
}

pub fn open(path: &Path) -> Option<fs::File> {
    let mut options = fs::File::options();
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.share_mode(1);
    }
    options.read(true).open(path).ok()
}

pub fn stream(file: &mut fs::File, size: u64, chunk: usize) -> Option<Key> {
    if size == 0 || chunk == 0 {
        return None;
    }
    let mut block = vec![0; size.min(chunk as u64) as usize];
    let mut hash = XxHash3_128::new();
    let mut left = size;
    while left > 0 {
        let n = left.min(block.len() as u64) as usize;
        file.read_exact(&mut block[..n]).ok()?;
        hash.write(&block[..n]);
        left -= n as u64;
    }
    Some(hash.finish_128().to_le_bytes())
}

// A digest is reusable only on the same file, after the last timestamp
// tick has settled. A write that restores mtime still moves change time.
fn stamp(file: &fs::File, role: &str) -> Option<Key> {
    use bald_input_name as name;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() == 0 || name::changed_recently(&meta) {
        return None;
    }
    let change = name::handle_change_time_ns(file, &meta);
    if change == 0 {
        return None;
    }
    #[cfg(unix)]
    let id = name::metadata_identity(&meta);
    #[cfg(windows)]
    let id = {
        use std::time::{Duration, SystemTime, UNIX_EPOCH};
        let time = UNIX_EPOCH.checked_add(Duration::from_nanos(change.checked_sub(11644473600000000000)?))?;
        if name::racy_at(time, SystemTime::now()) || !bald_output_windows_map::on_local_volume(file) {
            return None;
        }
        name::file_identity(file, &meta)?
    };
    if id.inode == 0 {
        return None;
    }
    let mut hash = XxHash3_128::new();
    hash.write(role.as_bytes());
    for n in [id.device, id.inode, id.size, id.mtime_ns, change] {
        hash.write(&n.to_le_bytes());
    }
    Some(hash.finish_128().to_le_bytes())
}

pub fn memo(
    file: &mut fs::File,
    base: Option<&Path>,
    role: &str,
    compute: impl FnOnce(&mut fs::File) -> Option<Key>,
) -> Option<Key> {
    let Some(base) = base else { return compute(file) };
    let Some(key) = stamp(file, role) else { return compute(file) };
    let mut path = base.to_owned();
    path.add_extension(role);
    let artifact = Artifact { path, magic: b"BC2SUM01", key };
    if let Some(hit) = artifact.read().and_then(|v| v.try_into().ok())
        && stamp(file, role) == Some(key)
    {
        return Some(hit);
    }
    let value = compute(file)?;
    if stamp(file, role) == Some(key) {
        // Without the memo, the next link computes it again.
        let _ = artifact.save(base, &value);
    }
    Some(value)
}

#[cfg(test)]
mod tests {
    use super::{memo, open, stream};
    use std::fs;

    #[test]
    fn repeated_reads_skip_content_but_recheck_same_length_edits() {
        let dir = tempfile::tempdir().unwrap();
        let input = dir.path().join("db");
        let base = dir.path().join("app");
        fs::write(&input, b"before").unwrap();
        let time = fs::metadata(&input).unwrap().modified().unwrap();
        let read = |expected: Option<bool>| {
            let mut file = open(&input).unwrap();
            let mut computed = false;
            let result = memo(&mut file, Some(&base), "c2test", |f| {
                computed = true;
                stream(f, 6, 4)
            })
            .unwrap();
            if let Some(required) = expected {
                assert_eq!(computed, required);
            }
            result
        };
        // The time guard also covers filesystems with two-second ticks.
        std::thread::sleep(std::time::Duration::from_millis(2100));
        let old = read(Some(true));
        assert_eq!(read(Some(false)), old);
        let path = base.with_extension("c2test");
        let mut record = fs::read(&path).unwrap();
        *record.last_mut().unwrap() ^= 1;
        fs::write(path, record).unwrap();
        assert_eq!(read(Some(true)), old);
        fs::write(&input, b"after!").unwrap();
        fs::File::options().write(true).open(&input).unwrap().set_modified(time).unwrap();
        assert_ne!(read(Some(true)), old);
    }
}
