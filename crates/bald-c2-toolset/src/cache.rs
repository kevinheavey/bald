//! Bind selections and lazy symbol indexes to the active compiler. Wine
//! cannot use Win32 version APIs on the host, so require the exact worker
//! and DLL bytes that produced the recorded version and selection.
use bald_c2_symbols::reuse::IndexKey;
use std::cell::{Cell, OnceCell};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

type Key = [u8; 16];
const SELECTION: &[u8; 8] = b"BC2SEL02";
const INDEX: &[u8; 8] = b"BC2IDX01";

pub(crate) struct Artifact {
    path: PathBuf,
    magic: &'static [u8; 8],
    key: Key,
}

impl Artifact {
    pub(crate) fn selection(path: PathBuf, key: Key) -> Self {
        Self { path, magic: SELECTION, key }
    }

    fn checksum(&self, body: &[u8]) -> Key {
        let mut hash = XxHash3_128::new();
        hash.write(self.magic);
        hash.write(&self.key);
        hash.write(body);
        hash.finish_128().to_le_bytes()
    }

    pub(crate) fn read(&self) -> Option<Vec<u8>> {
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

    pub(crate) fn save(&self, output: &Path, data: &[u8]) -> Option<()> {
        let path = &self.path;
        let exists = match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                fs::File::open(path).ok()?.read_exact(&mut magic).ok()?;
                if &magic != self.magic && !(self.magic == SELECTION && &magic == b"BC2SEL01") {
                    return None;
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            _ => return None,
        };
        if !exists {
            bald_default_cache::prepare_cache_directory(path, output);
        }
        let mut temp = tempfile::NamedTempFile::new_in(path.parent()?).ok()?;
        temp.write_all(self.magic).ok()?;
        temp.write_all(&self.key).ok()?;
        temp.write_all(&self.checksum(data)).ok()?;
        temp.write_all(data).ok()?;
        if exists {
            temp.persist(path).ok()?;
        } else {
            temp.persist_noclobber(path).ok()?;
        }
        Some(())
    }
}

struct Compiler {
    key: Key,
    path: PathBuf,
    version: Option<[u16; 4]>,
}

fn hash_file(hash: &mut XxHash3_128, path: &Path) -> Option<()> {
    let mut file = fs::File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() == 0 {
        return None;
    }
    hash.write(&meta.len().to_le_bytes());
    let mut block = vec![0; 256 * 1024];
    let mut left = meta.len();
    while left > 0 {
        let n = left.min(block.len() as u64) as usize;
        file.read_exact(&mut block[..n]).ok()?;
        hash.write(&block[..n]);
        left -= n as u64;
    }
    Some(())
}

impl Compiler {
    fn identify(machine: u16, one_shot: bool) -> Option<Self> {
        let path = crate::compiler(machine).ok()?;
        let mut hash = XxHash3_128::new();
        hash.write(&machine.to_le_bytes());
        hash.write(&[u8::from(one_shot), u8::from(cfg!(windows)), u8::from(cfg!(target_arch = "aarch64"))]);
        #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
        let version = {
            let version = crate::verify::check(&path, machine).ok()?.1;
            for word in version {
                hash.write(&word.to_le_bytes());
            }
            if !one_shot {
                hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-pe.exe"))?;
            }
            Some(version)
        };
        #[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
        let (path, version) = {
            let name = path.to_str()?;
            let (host, windows) = if path.is_absolute() {
                (path.clone(), PathBuf::from(format!("Z:{}", name.replace('/', "\\"))))
            } else {
                let local = name.strip_prefix("Z:").or_else(|| name.strip_prefix("z:"))?;
                (PathBuf::from(local.replace('\\', "/")), path)
            };
            if !host.is_absolute() {
                return None;
            }
            hash_file(&mut hash, &host)?;
            hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-c2.exe"))?;
            (windows, None)
        };
        hash.write(path.as_os_str().as_encoded_bytes());
        Some(Self { key: hash.finish_128().to_le_bytes(), path, version })
    }
}

/// Only consult the toolset and cache directory if an index or selection
/// can actually be used. A transitive library can add more index batches.
pub struct Cache<'a> {
    output: &'a Path,
    option: Option<&'a str>,
    machine: u16,
    one_shot: bool,
    state: OnceCell<Option<(PathBuf, Compiler)>>,
    batch: Cell<usize>,
    indexed: Cell<bool>,
}

impl<'a> Cache<'a> {
    pub fn new(output: &'a Path, option: Option<&'a str>, machine: u16, one_shot: bool) -> Self {
        Self {
            output,
            option,
            machine,
            one_shot,
            state: OnceCell::new(),
            batch: Cell::new(0),
            indexed: Cell::new(false),
        }
    }

    fn state(&self) -> Option<&(PathBuf, Compiler)> {
        self.state
            .get_or_init(|| {
                let path = match bald_env::cache(self.option, false) {
                    bald_env::CacheMode::Disabled => return None,
                    bald_env::CacheMode::Default => bald_default_cache::default_cache_path(self.output)?,
                    bald_env::CacheMode::Path(path) => path,
                };
                Some((path, Compiler::identify(self.machine, self.one_shot)?))
            })
            .as_ref()
    }

    pub(crate) fn compiler_path(&self, version: [u16; 4]) -> Option<&Path> {
        let compiler = &self.state()?.1;
        compiler.version.is_none_or(|v| v == version).then_some(&compiler.path)
    }

    pub(crate) fn selection(&self) -> Option<Artifact> {
        let (base, compiler) = self.state()?;
        let mut path = base.clone();
        path.add_extension("c2sel");
        Some(Artifact::selection(path, compiler.key))
    }

    pub fn index_phase(&self) -> Option<&'static str> {
        (self.batch.get() != 0).then(|| if self.indexed.get() { "pe-c2-index-worker" } else { "pe-c2-index-reuse" })
    }

    pub fn index(
        &self,
        inputs: &[&[u8]],
        worker: impl FnOnce(u16, bool) -> anyhow::Result<Vec<u8>>,
    ) -> anyhow::Result<Vec<u8>> {
        let run = || {
            self.indexed.set(true);
            worker(self.machine, self.one_shot)
        };
        let batch = self.batch.get();
        self.batch.set(batch + 1);
        let Some((base, compiler)) = self.state() else { return run() };
        let Some(key) = IndexKey::new(&compiler.key, inputs) else { return run() };
        let mut path = base.clone();
        path.add_extension(format!("c2idx.{batch}"));
        let artifact = Artifact { path, magic: INDEX, key: key.digest };
        if let Some(names) = artifact.read() {
            return Ok(names);
        }
        let names = run()?;
        artifact.save(self.output, &names);
        Ok(names)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ir(id: u8) -> Vec<u8> {
        let mut data = vec![0; 32 + 60 + 14];
        data[0] = id;
        let body = &mut data[32..];
        body[2] = 1;
        body[20..28].copy_from_slice(b".cil$db\0");
        body[36] = 14;
        body[40] = 60;
        body[60..].copy_from_slice(&[12, 0, 10, 0, 3, 4, 4, 0, 0, 0, 11, 2, 1, 16]);
        data
    }

    #[test]
    fn lazy_indexes_require_the_same_ordered_inputs_and_compiler() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("app");
        let file = dir.path().join("app.c2idx.0");
        let calls = Cell::new(0);
        let link = |id, inputs: &[&[u8]]| {
            let cache = Cache::new(&path, None, 0x8664, true);
            let compiler = Compiler { key: [id; 16], path: path.clone(), version: None };
            assert!(cache.state.set(Some((path.clone(), compiler))).is_ok());
            assert_eq!(cache.index_phase(), None);
            let names = cache
                .index(inputs, |_, _| {
                    calls.set(calls.get() + 1);
                    Ok(vec![calls.get()])
                })
                .unwrap();
            assert_eq!(names, [calls.get()]);
            cache.index_phase().unwrap()
        };
        let (a, b) = (ir(1), ir(2));
        let inputs = &[a.as_slice(), b.as_slice()];
        assert_eq!(link(0, inputs), "pe-c2-index-worker");
        assert_eq!(link(0, inputs), "pe-c2-index-reuse");
        assert_eq!(link(0, &[&b, &a]), "pe-c2-index-worker");
        assert_eq!(link(1, &[&b, &a]), "pe-c2-index-worker");
        let mut bytes = fs::read(&file).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&file, bytes).unwrap();
        assert_eq!(link(1, &[&b, &a]), "pe-c2-index-worker");
        assert_eq!(link(1, &[b"unknown"]), "pe-c2-index-worker");
        assert_eq!(link(1, &[b"unknown"]), "pe-c2-index-worker");
        fs::write(&file, b"unrelated file").unwrap();
        assert_eq!(link(1, inputs), "pe-c2-index-worker");
        assert_eq!(fs::read(file).unwrap(), b"unrelated file");
    }
}
