//! One private object per output. C2 updates the PGD even for
//! /USEPROFILE, so bind a successful generation to the database it left.
use anyhow::{Context, Result, ensure};
use bald_env::CacheMode;
use bald_file_ranges::FileRanges;
use bald_pdb_msf::msf::Reader;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

const MAGIC: &[u8; 8] = b"BC2PGO02";
type Digest = [u8; 16];

pub struct Cache {
    database: PathBuf,
    output: PathBuf,
    path: Option<PathBuf>,
    input_profile: Option<Digest>,
    selection: Option<Digest>,
    hit: Option<(Vec<u8>, Vec<u8>)>,
}

// Hash the logical streams, including external edits absent from merge
// history. C2 advances the MSF age and repacks pages even on a cache hit.
// Stream zero is the previous directory, not part of the current profile.
fn digest(database: &Path) -> Option<Digest> {
    let mut options = File::options();
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.share_mode(1); // FILE_SHARE_READ
    }
    let mut file = options.read(true).open(database).ok()?;
    let ranges = FileRanges::new(file.try_clone().ok()?).ok()?;
    let reader = Reader::from_ranges(&ranges).ok()?;
    let mut hash = XxHash3_128::new();
    let mut block = vec![0; 256 * 1024];
    for index in 1..reader.stream_count() {
        let Some(runs) = reader.stream_runs(index) else {
            hash.write(&u64::MAX.to_le_bytes());
            continue;
        };
        let size: usize = runs.iter().map(|&(_, len)| len).sum();
        hash.write(&(size as u64).to_le_bytes());
        let mut first = true;
        for (offset, mut len) in runs {
            file.seek(SeekFrom::Start(offset as u64)).ok()?;
            while len > 0 {
                let n = len.min(block.len());
                file.read_exact(&mut block[..n]).ok()?;
                if index == 1 && first && n >= 12 {
                    // The PDB info header stores its age after the version and signature.
                    block[8..12].fill(0);
                }
                hash.write(&block[..n]);
                len -= n;
                first = false;
            }
        }
    }
    Some(hash.finish_128().to_le_bytes())
}

/// Unlike whole-object reuse, incremental C2 may copy functions after a
/// selection change. Match the profile, mode and path before staging any IPDB.
pub fn incremental_digest(mode: u8, path: &Path) -> Result<Digest> {
    let mut hash = XxHash3_128::new();
    hash.write(b"PGO initialization v3");
    hash.write(&[mode]);
    hash.write(&digest(path).context("reading incremental MSVC profile database")?);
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
        let path = match bald_env::cache(option, false) {
            CacheMode::Disabled => None,
            CacheMode::Default => bald_default_cache::default_cache_path(output),
            CacheMode::Path(path) => Some(path),
        }
        .map(|mut path| {
            path.add_extension("pgo");
            path
        });
        // C2 can hold the PGD exclusively by the time selection completes.
        // Snapshot after merging counts, before initialization. Skip the
        // read on cold links and when caching is disabled.
        let input_profile = path.as_ref().filter(|path| path.is_file()).and_then(|_| digest(&database));
        Box::new(Self { database, output: output.to_owned(), path, input_profile, selection: None, hit: None })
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
            self.store(selection, bytes, owners);
        }
        Ok(())
    }

    fn store(&self, selection: Digest, object: &[u8], owners: &[u8]) -> Option<()> {
        let path = self.path.as_ref()?;
        let exists = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                File::open(path).ok()?.read_exact(&mut magic).ok()?;
                if &magic != MAGIC && &magic != b"BC2PGO01" {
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
        let header = [MAGIC.as_slice(), &selection, &profile, &checksum(selection, profile, object, owners)].concat();
        temp.write_all(&header).ok()?;
        temp.write_all(&u32::try_from(object.len()).ok()?.to_le_bytes()).ok()?;
        temp.write_all(object).ok()?;
        temp.write_all(owners).ok()?;
        if exists {
            temp.persist(path).ok()?;
        } else {
            temp.persist_noclobber(path).ok()?;
        }
        Some(())
    }
}
