//! One private release object per output. C2 updates the PGD even for
//! /USEPROFILE, so bind a successful generation to the database it left.
use anyhow::{Context, Result, ensure};
use bald_env::CacheMode;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

const MAGIC: &[u8; 8] = b"BC2PGO01";
type Digest = [u8; 16];

pub struct Cache {
    database: PathBuf,
    output: PathBuf,
    path: Option<PathBuf>,
    selection: Option<Digest>,
    hit: Option<Vec<u8>>,
}

// Hash the entire PGD, including external updates not reflected in merge
// history. Neither the size nor a filesystem timestamp proves equality.
fn digest(database: &Path) -> Option<Digest> {
    let mut options = File::options();
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.share_mode(1); // FILE_SHARE_READ
    }
    let mut file = options.read(true).open(database).ok()?;
    let mut hash = XxHash3_128::new();
    let mut block = vec![0; 256 * 1024];
    loop {
        let n = file.read(&mut block).ok()?;
        if n == 0 {
            return Some(hash.finish_128().to_le_bytes());
        }
        hash.write(&block[..n]);
    }
}

/// Unlike whole-object reuse, incremental C2 may copy functions after a
/// selection change. Match the profile, mode and path before staging any IPDB.
pub fn incremental_digest(mode: u8, path: &Path) -> Result<Digest> {
    let mut hash = XxHash3_128::new();
    hash.write(b"PGO imports v2");
    hash.write(&[mode]);
    hash.write(&digest(path).context("reading incremental MSVC profile database")?);
    hash.write(path.as_os_str().as_encoded_bytes());
    Ok(hash.finish_128().to_le_bytes())
}

fn checksum(selection: Digest, profile: Digest, object: &[u8]) -> Digest {
    let mut hash = XxHash3_128::new();
    hash.write(MAGIC);
    hash.write(&selection);
    hash.write(&profile);
    hash.write(object);
    hash.finish_128().to_le_bytes()
}

impl Cache {
    pub fn new(output: &Path, database: PathBuf, option: Option<&str>) -> Box<Self> {
        let path = match bald_env::cache(option, false) {
            CacheMode::Disabled => None,
            CacheMode::Default => bald_default_cache::default_cache_path(output),
            CacheMode::Path(path) => Some(path),
        }
        .map(|mut path| {
            path.add_extension("pgo");
            path
        });
        Box::new(Self { database, output: output.to_owned(), path, selection: None, hit: None })
    }

    // Only a current companion with a complete selection can offer a key.
    pub fn lookup(&mut self, key: &[u8]) -> Result<Vec<u8>> {
        ensure!(self.selection.is_none(), "duplicate MSVC profile selection");
        let selection = key.try_into().context("invalid MSVC profile selection")?;
        self.selection = Some(selection);
        self.hit = self.load(selection);
        Ok(vec![u8::from(self.hit.is_some())])
    }

    fn load(&self, selection: Digest) -> Option<Vec<u8>> {
        let path = self.path.as_ref()?;
        let meta = fs::symlink_metadata(path).ok()?;
        if !meta.is_file() || meta.len() > u64::from(u32::MAX) {
            return None;
        }
        let mut file = File::open(path).ok()?;
        let mut header = [0; 56];
        file.read_exact(&mut header).ok()?;
        if &header[..8] != MAGIC || header[8..24] != selection {
            return None;
        }
        let profile = digest(&self.database)?;
        if header[24..40] != profile {
            return None;
        }
        let mut object = Vec::new();
        file.read_to_end(&mut object).ok()?;
        (!object.is_empty() && header[40..] == checksum(selection, profile, &object)).then_some(object)
    }

    pub fn finish(self, object: &mut Option<Vec<u8>>) -> Result<()> {
        if let Some(hit) = self.hit {
            ensure!(object.is_none(), "unexpected C2 output on a profile cache hit");
            *object = Some(hit);
        } else if let (Some(selection), Some(bytes)) = (self.selection, object) {
            // A cache failure must never fail the link.
            self.store(selection, bytes);
        }
        Ok(())
    }

    fn store(&self, selection: Digest, object: &[u8]) -> Option<()> {
        let path = self.path.as_ref()?;
        let exists = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                File::open(path).ok()?.read_exact(&mut magic).ok()?;
                if &magic != MAGIC {
                    return None;
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            _ => return None,
        };
        if !exists {
            bald_default_cache::prepare_cache_directory(path, &self.output);
        }
        let mut temp = tempfile::NamedTempFile::new_in(path.parent()?).ok()?;
        let profile = digest(&self.database)?;
        let header = [MAGIC.as_slice(), &selection, &profile, &checksum(selection, profile, object)].concat();
        temp.write_all(&header).ok()?;
        temp.write_all(object).ok()?;
        if exists {
            temp.persist(path).ok()?;
        } else {
            temp.persist_noclobber(path).ok()?;
        }
        Some(())
    }
}
