//! One private object per output. C2 updates the PGD even for
//! /USEPROFILE, so bind a successful generation to the database it left.
use anyhow::{Context, Result, ensure};
use bald_c2_artifacts::profile::digest;
use bald_env::CacheMode;
use bald_failure::Failure;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

const MAGIC: &[u8; 8] = b"BC2PGO02";
type Digest = [u8; 16];

pub struct Cache {
    database: Option<PathBuf>,
    output: PathBuf,
    path: Option<PathBuf>,
    input_profile: Option<Digest>,
    selection: Option<Digest>,
    hit: Option<(Vec<u8>, Vec<u8>)>,
}

/// Unlike whole-object reuse, incremental C2 may copy functions after a
/// selection change. Match the profile, mode and path before staging any IPDB.
pub fn incremental_digest(mode: u8, path: &Path) -> Result<Digest> {
    incremental_cached(mode, path, None)
}

pub fn incremental_cached(mode: u8, path: &Path, base: Option<&Path>) -> Result<Digest> {
    let mut hash = XxHash3_128::new();
    hash.write(b"PGO initialization v3");
    hash.write(&[mode]);
    hash.write(&digest(path, base).context("reading incremental MSVC profile database")?);
    hash.write(path.as_os_str().as_encoded_bytes());
    Ok(hash.finish_128().to_le_bytes())
}

fn checksum(selection: Digest, profile: Digest, object: &[u8], owners: &[u8]) -> Digest {
    let mut hash = XxHash3_128::new();
    hash.write(MAGIC);
    hash.write(&selection);
    hash.write(&profile);
    hash.write(&(object.len() as u64).to_le_bytes());
    hash.write(object);
    hash.write(owners);
    hash.finish_128().to_le_bytes()
}

impl Cache {
    pub fn new(output: &Path, database: PathBuf, option: Option<&str>) -> Box<Self> {
        Self::open(output, Some(database), option)
    }

    pub fn open(output: &Path, database: Option<PathBuf>, option: Option<&str>) -> Box<Self> {
        let path = match bald_env::cache(option, false) {
            CacheMode::Disabled => None,
            CacheMode::Default => bald_default_cache::default_cache_path(output),
            CacheMode::Path(path) => Some(path),
        }
        .map(|mut path| {
            path.add_extension(if database.is_some() { "pgo" } else { "ltcg" });
            path
        });
        // C2 can hold the PGD exclusively by the time selection completes.
        // Snapshot after merging counts, before initialization. Skip the
        // read on cold links and when caching is disabled.
        let input_profile = match &database {
            None => Some([0; 16]),
            Some(db) => path.as_ref().filter(|path| path.is_file()).and_then(|p| digest(db, Some(p))),
        };
        Box::new(Self { database, output: output.to_owned(), path, input_profile, selection: None, hit: None })
    }

    pub fn bind_worker(&mut self, key: Option<Digest>) {
        let Some(key) = key else {
            self.path = None;
            return;
        };
        if let Some(path) = &mut self.path {
            path.add_extension(format!("{:032x}", u128::from_le_bytes(key)));
            if let Some(db) = &self.database {
                self.input_profile = path.is_file().then(|| digest(db, Some(path))).flatten();
            }
        }
    }

    // Only a current companion with a complete selection can offer a key.
    pub fn lookup(&mut self, key: &[u8]) -> Result<Vec<u8>> {
        ensure!(self.selection.is_none(), "duplicate MSVC profile selection");
        let selection = key.try_into().context("invalid MSVC profile selection")?;
        self.selection = Some(selection);
        self.hit = self.load(selection);
        Ok(vec![u8::from(self.hit.is_some())])
    }

    fn load(&self, selection: Digest) -> Option<(Vec<u8>, Vec<u8>)> {
        let profile = self.input_profile?;
        let path = self.path.as_ref()?;
        let meta = fs::symlink_metadata(path).ok()?;
        if !meta.is_file() || meta.len() > u64::from(u32::MAX) {
            return None;
        }
        let mut file = File::open(path).ok()?;
        let mut header = [0; 60];
        file.read_exact(&mut header).ok()?;
        if &header[..8] != MAGIC || header[8..24] != selection || header[24..40] != profile {
            return None;
        }
        let mut object = Vec::new();
        file.read_to_end(&mut object).ok()?;
        let size = u32::from_le_bytes(header[56..].try_into().ok()?) as usize;
        if size == 0 || size > object.len() {
            return None;
        }
        let owners = object.split_off(size);
        (header[40..56] == checksum(selection, profile, &object, &owners)).then_some((object, owners))
    }

    pub fn finish(self, object: &mut Option<Vec<u8>>) -> Result<()> {
        self.finish_with_owners(object, &mut Vec::new())
    }

    pub fn finish_with_owners(self, object: &mut Option<Vec<u8>>, owners: &mut Vec<u8>) -> Result<()> {
        if let Some((hit, table)) = self.hit {
            ensure!(object.is_none(), "unexpected C2 output on a profile cache hit");
            *object = Some(hit);
            *owners = table;
        } else if let (Some(selection), Some(bytes)) = (self.selection, object) {
            // A cache failure must never fail the link.
            let _ = self.store(selection, bytes, owners);
        }
        Ok(())
    }

    fn store(&self, selection: Digest, object: &[u8], owners: &[u8]) -> Result<(), Failure> {
        let path = self.path.as_ref().ok_or(Failure::Unproven)?;
        let exists = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                File::open(path).map_err(|_| Failure::Io)?.read_exact(&mut magic).map_err(|_| Failure::Io)?;
                if &magic != MAGIC && &magic != b"BC2PGO01" {
                    return Err(Failure::Malformed);
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            _ => return Err(Failure::Io),
        };
        if !exists {
            bald_default_cache::prepare_cache_directory(path, &self.output);
        }
        let mut temp =
            tempfile::NamedTempFile::new_in(path.parent().ok_or(Failure::Unproven)?).map_err(|_| Failure::Io)?;
        let profile = match &self.database {
            Some(db) => digest(db, Some(path)).ok_or(Failure::Unproven)?,
            None => [0; 16],
        };
        let header = [MAGIC.as_slice(), &selection, &profile, &checksum(selection, profile, object, owners)].concat();
        temp.write_all(&header).map_err(|_| Failure::Io)?;
        temp.write_all(&u32::try_from(object.len()).map_err(|_| Failure::DoesNotFit)?.to_le_bytes())
            .map_err(|_| Failure::Io)?;
        temp.write_all(object).map_err(|_| Failure::Io)?;
        temp.write_all(owners).map_err(|_| Failure::Io)?;
        if exists {
            temp.persist(path).map_err(|_| Failure::Io)?;
        } else {
            temp.persist_noclobber(path).map_err(|_| Failure::Io)?;
        }
        Ok(())
    }
}
