//! Bind selections and lazy symbol indexes to the active compiler. Wine
//! cannot use Win32 version APIs on the host, so require the exact worker
//! and DLL bytes that produced the recorded version and selection.
use bald_c2_symbols::reuse::IndexKey;
use std::cell::{Cell, OnceCell};
#[cfg(test)]
use std::fs;

use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

pub(crate) use bald_c2_artifacts::Artifact;
use bald_c2_artifacts::INDEX;
type Key = [u8; 16];

struct Compiler {
    key: Key,
    path: PathBuf,
    version: Option<[u16; 4]>,
}

fn hash_file(hash: &mut XxHash3_128, path: &Path, base: &Path, role: &str) -> Option<()> {
    let mut file = bald_c2_artifacts::open(path)?;
    let digest = bald_c2_artifacts::memo(&mut file, Some(base), role, |file| {
        bald_c2_artifacts::stream(file, file.metadata().ok()?.len(), 256 * 1024)
    })?;
    hash.write(&digest);
    Some(())
}

impl Compiler {
    fn identify(machine: u16, one_shot: bool, base: &Path) -> Option<Self> {
        let path = crate::compiler(machine).ok()?;
        let mut hash = XxHash3_128::new();
        hash.write(&machine.to_le_bytes());
        hash.write(&[u8::from(one_shot), u8::from(cfg!(windows)), u8::from(cfg!(target_arch = "aarch64"))]);
        #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
        let version = {
            let version = match crate::verify::check(&path, machine) {
                Ok((_, version)) => version,
                Err(error) => {
                    let patch = error.downcast_ref::<crate::UnknownPatch>()?;
                    hash_file(
                        &mut hash,
                        &std::env::current_exe().ok()?.with_file_name(patch.companion_name()),
                        base,
                        "c2patch",
                    )?;
                    patch.version
                }
            };
            for word in version {
                hash.write(&word.to_le_bytes());
            }
            if !one_shot {
                hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-pe.exe"), base, "c2worker")?;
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
            hash_file(&mut hash, &host, base, "c2dll")?;
            hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-c2.exe"), base, "c2worker")?;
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
                let compiler = Compiler::identify(self.machine, self.one_shot, &path)?;
                Some((path, compiler))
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

    pub fn base(&self) -> Option<&Path> {
        Some(&self.state()?.0)
    }

    pub fn index(
        &self,
        inputs: &[&[u8]],
        worker: impl FnOnce(u16, bool, &[&[u8]]) -> anyhow::Result<Vec<u8>>,
    ) -> anyhow::Result<Vec<u8>> {
        let run = |missing: &[&[u8]]| {
            self.indexed.set(true);
            worker(self.machine, self.one_shot, missing)
        };
        let batch = self.batch.get();
        self.batch.set(batch + 1);
        let Some((base, compiler)) = self.state() else { return run(inputs) };
        let Some(keys) = IndexKey::new(inputs) else { return run(inputs) };
        let mut path = base.clone();
        path.add_extension(format!("c2idx.{batch}"));
        let artifact = Artifact { path, magic: INDEX, key: compiler.key };
        let prior = artifact.read().unwrap_or_default();
        let mut old = prior.as_slice();
        let mut known = std::collections::HashMap::new();
        while let Some((key, next)) = old.split_first_chunk::<16>() {
            old = next;
            let Some(names) = record(&mut old) else { break };
            known.insert(*key, names);
        }
        let missing: Vec<_> = inputs
            .iter()
            .zip(&keys.members)
            .filter_map(|(&bytes, k)| (!known.contains_key(k)).then_some(bytes))
            .collect();
        let fresh = if missing.is_empty() { Vec::new() } else { run(&missing)? };
        let mut rest = fresh.as_slice();
        let mut names = Vec::new();
        let mut update = Vec::new();
        for key in &keys.members {
            let data = match known.get(key) {
                Some(&data) => data,
                None => record(&mut rest).ok_or_else(|| anyhow::anyhow!("truncated C2 index"))?,
            };
            names.extend_from_slice(data);
            if !missing.is_empty() {
                update.extend_from_slice(key);
                update.extend_from_slice(data);
            }
        }
        anyhow::ensure!(rest.is_empty(), "trailing C2 index");
        if !update.is_empty() {
            artifact.save(self.output, &update);
        }
        Ok(names)
    }
}

// Each member has zero or more terminated names and a final empty name.
fn record<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let mut len = 0;
    loop {
        let n = bytes.get(len..)?.iter().position(|&c| c == 0)?;
        len += n + 1;
        if n == 0 {
            return bytes.split_off(..len);
        }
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
                .index(inputs, |_, _, missing| {
                    calls.set(missing.len());
                    Ok(missing.iter().flat_map(|v| [v[0], 0, 0]).collect())
                })
                .unwrap();
            assert_eq!(names, inputs.iter().flat_map(|v| [v[0], 0, 0]).collect::<Vec<_>>());
            cache.index_phase().unwrap()
        };
        let (a, b) = (ir(1), ir(2));
        let inputs = &[a.as_slice(), b.as_slice()];
        assert_eq!(link(0, inputs), "pe-c2-index-worker");
        assert_eq!(link(0, inputs), "pe-c2-index-reuse");
        assert_eq!(link(0, &[&b, &a]), "pe-c2-index-reuse");
        assert_eq!(link(0, &[&b, &ir(3)]), "pe-c2-index-worker");
        assert_eq!(calls.get(), 1);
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
