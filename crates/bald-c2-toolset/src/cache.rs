//! Bind selections and lazy symbol indexes to the active compiler. Wine
//! cannot use Win32 version APIs on the host, so require the exact worker
//! and DLL bytes that produced the recorded version and selection.
use bald_c2_symbols::reuse::IndexKey;
use bald_failure::Failure;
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

fn hash_file(hash: &mut XxHash3_128, path: &Path, base: &Path, role: &str) -> Result<(), Failure> {
    let mut file = bald_c2_artifacts::open(path).ok_or(Failure::Io)?;
    let digest = bald_c2_artifacts::memo(&mut file, Some(base), role, |file| {
        bald_c2_artifacts::stream(file, file.metadata().ok()?.len(), 256 * 1024)
    })
    .ok_or(Failure::Unproven)?;
    hash.write(&digest);
    Ok(())
}

impl Compiler {
    fn identify(machine: u16, one_shot: bool, base: &Path, helper: Option<&Path>) -> Option<Self> {
        let path = crate::compiler(machine).ok()?;
        let mut hash = XxHash3_128::new();
        if let Some(worker) = helper {
            hash.write(b"explicit BC26");
            hash.write(worker.as_os_str().as_encoded_bytes());
            hash_file(&mut hash, worker, base, "c2explicit").ok()?;
            #[cfg(windows)]
            hash_file(&mut hash, &path, base, "c2explicitdll").ok()?;
        }
        hash.write(&machine.to_le_bytes());
        hash.write(&[u8::from(one_shot), u8::from(cfg!(windows)), u8::from(cfg!(target_arch = "aarch64"))]);
        #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
        let version = {
            let version = match crate::verify::check(&path, machine) {
                Ok((_, version)) => version,
                Err(error) => {
                    let patch = error.downcast_ref::<crate::UnknownPatch>()?;
                    if helper.is_none() {
                        hash_file(
                            &mut hash,
                            &std::env::current_exe().ok()?.with_file_name(patch.companion_name()),
                            base,
                            "c2patch",
                        )
                        .ok()?;
                    }
                    patch.version
                }
            };
            for word in version {
                hash.write(&word.to_le_bytes());
            }
            if !one_shot && helper.is_none() {
                hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-pe.exe"), base, "c2worker")
                    .ok()?;
            }
            Some(version)
        };
        #[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
        let (path, version) = {
            #[cfg(unix)]
            let (host, windows) = {
                let drives = bald_c2_artifacts::wine::Drives::current();
                let host = drives.host(&path)?;
                let windows = if path.is_absolute() { drives.windows(&path)? } else { path };
                (host, windows)
            };
            #[cfg(not(unix))]
            let (host, windows) = (path.clone(), path);
            hash_file(&mut hash, &host, base, "c2dll").ok()?;
            if helper.is_none() {
                hash_file(&mut hash, &std::env::current_exe().ok()?.with_file_name("bald-c2.exe"), base, "c2worker")
                    .ok()?;
            }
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
    pub helper: Option<&'a Path>,
    batch: Cell<usize>,
    indexed: Cell<bool>,
    pdb_read: std::sync::Arc<std::sync::atomic::AtomicU64>,
    index_workers: Cell<usize>,
    index_inputs: Cell<usize>,
    index_written: Cell<usize>,
    converted: Cell<usize>,
    conversion_bytes: Cell<usize>,
}

impl<'a> Cache<'a> {
    pub fn new(output: &'a Path, option: Option<&'a str>, machine: u16, one_shot: bool) -> Self {
        Self {
            output,
            helper: None,
            option,
            machine,
            one_shot,
            state: OnceCell::new(),
            batch: Cell::new(0),
            indexed: Cell::new(false),
            pdb_read: Default::default(),
            index_workers: Default::default(),
            index_inputs: Default::default(),
            index_written: Default::default(),
            converted: Default::default(),
            conversion_bytes: Default::default(),
        }
    }

    pub fn with_helper(mut self, helper: Option<&'a Path>) -> Self {
        self.helper = helper;
        self
    }
    pub fn identity(&self) -> Option<Key> {
        Some(self.state()?.1.key)
    }

    fn state(&self) -> Option<&(PathBuf, Compiler)> {
        self.state
            .get_or_init(|| {
                let path = match bald_env::cache(self.option, false) {
                    bald_env::CacheMode::Disabled => return None,
                    bald_env::CacheMode::Default => bald_default_cache::default_cache_path(self.output)?,
                    bald_env::CacheMode::Path(path) => path,
                };
                let compiler = Compiler::identify(self.machine, self.one_shot, &path, self.helper)?;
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

    pub(crate) fn pdb_cache(&self) -> bald_c2_symbols::reuse::PdbCache {
        self.base().map(|base| bald_c2_symbols::reuse::PdbCache::new(base, self.pdb_read.clone())).unwrap_or_default()
    }
    pub fn report(&self) {
        eprintln!(
            "bald: C2 work: indexed={} index_written={} pdb_read={} converted={} conversion_written={} index_workers={}",
            self.index_inputs.get(),
            self.index_written.get(),
            self.pdb_read.load(std::sync::atomic::Ordering::Relaxed),
            self.converted.get(),
            self.conversion_bytes.get(),
            self.index_workers.get()
        );
    }
    pub fn index_phase(&self) -> Option<&'static str> {
        (self.batch.get() != 0).then(|| if self.indexed.get() { "pe-c2-index-worker" } else { "pe-c2-index-reuse" })
    }

    pub fn base(&self) -> Option<&Path> {
        Some(&self.state()?.0)
    }

    /// Each per-file C2 session receives only its own IR and type server.
    /// Bound the number of artifacts by the number of selected modules.
    pub fn conversions<'b>(
        &self,
        modules: &[(usize, &'b [u8])],
        run: impl FnOnce(&[(usize, &'b [u8])]) -> anyhow::Result<Vec<Vec<u8>>>,
    ) -> anyhow::Result<Vec<Vec<u8>>> {
        let Some((base, compiler)) = self.state() else {
            self.converted.set(modules.len());
            return run(modules);
        };
        let bytes: Vec<_> = modules.iter().map(|m| m.1).collect();
        let keys = IndexKey::new(&bytes, self.pdb_cache());
        let artifact = |slot: usize, key: &Option<Key>| {
            let mut hash = XxHash3_128::new();
            hash.write(&compiler.key);
            hash.write(key.as_ref()?);
            Some(Artifact {
                key: hash.finish_128().to_le_bytes(),
                path: base.with_added_extension(format!("c2obj.{slot}")),
                magic: b"BC2CVT01",
            })
        };
        let mut artifacts: Vec<_> = keys.members.iter().enumerate().map(|(i, key)| artifact(i, key)).collect();
        let mut result: Vec<_> = artifacts.iter().map(|a| a.as_ref().and_then(Artifact::read)).collect();
        // CVTCIL opens /Zi databases for writing and advances their ages.
        // Keep the read guard for lookup only. When a shared server needs
        // conversion, regenerate its whole group against the new database.
        use bald_c2_inputs::producer::{TypeSource, type_source};
        let mut servers = std::collections::HashSet::new();
        let mut unknown = false;
        for (&input, hit) in bytes.iter().zip(&result) {
            if hit.is_none() {
                match type_source(input) {
                    TypeSource::Server(id) => {
                        servers.insert(id);
                    }
                    TypeSource::Unknown => unknown = true,
                    TypeSource::Embedded => {}
                }
            }
        }
        let mut refresh = Vec::new();
        if !servers.is_empty() || unknown {
            for (i, &input) in bytes.iter().enumerate() {
                if let TypeSource::Server(id) = type_source(input)
                    && (unknown || servers.contains(&id))
                {
                    result[i] = None;
                    refresh.push(i);
                }
            }
        }
        let missing: Vec<_> = modules.iter().zip(&result).filter_map(|(&m, r)| r.is_none().then_some(m)).collect();
        self.converted.set(missing.len());
        if !missing.is_empty() {
            drop(keys);
            let output = run(&missing)?;
            anyhow::ensure!(output.len() == missing.len(), "incomplete conversion");
            // Bind converted COFF to the PDB left by the last session.
            let updated: Vec<_> = refresh.iter().map(|&i| bytes[i]).collect();
            let current = IndexKey::new(&updated, self.pdb_cache());
            for (i, key) in refresh.into_iter().zip(&current.members) {
                if artifacts[i].is_some() {
                    artifacts[i] = artifact(i, key);
                }
            }
            for ((slot, artifact), data) in result.iter_mut().zip(&artifacts).filter(|(r, _)| r.is_none()).zip(output) {
                if let Some(artifact) = artifact
                    && artifact.save(self.output, &data).is_ok()
                {
                    self.conversion_bytes.set(self.conversion_bytes.get() + data.len() + 40);
                }
                *slot = Some(data);
            }
        }
        Ok(result.into_iter().flatten().collect())
    }

    pub fn index(
        &self,
        inputs: &[&[u8]],
        worker: impl FnOnce(u16, bool, &[&[u8]]) -> anyhow::Result<Vec<u8>>,
    ) -> anyhow::Result<Vec<u8>> {
        let run = |missing: &[&[u8]]| {
            self.index_workers.set(self.index_workers.get() + 1);
            self.indexed.set(true);
            self.index_inputs.set(self.index_inputs.get() + missing.len());
            worker(self.machine, self.one_shot, missing)
        };
        let batch = self.batch.get();
        self.batch.set(batch + 1);
        let Some((base, compiler)) = self.state() else { return run(inputs) };
        let keys = IndexKey::new(inputs, self.pdb_cache());
        let mut path = base.clone();
        path.add_extension(format!("c2idx.{batch}"));
        let artifact = Artifact { path, magic: INDEX, key: compiler.key };
        let prior = artifact.read().unwrap_or_default();
        // A bounded overlay absorbs small edits on large libraries. Keys are
        // content hashes, so either snapshot can safely outlive the other.
        let overlay = Artifact { path: artifact.path.with_added_extension("delta"), magic: INDEX, key: compiler.key };
        let delta = if prior.len() >= 16384 { overlay.read().unwrap_or_default() } else { Vec::new() };
        let mut known = std::collections::HashMap::new();
        for mut old in [prior.as_slice(), delta.as_slice()] {
            while let Some((key, next)) = old.split_first_chunk::<16>() {
                old = next;
                let Some(names) = record(&mut old) else { break };
                known.insert(*key, names);
            }
        }
        let missing: Vec<_> = inputs
            .iter()
            .zip(&keys.members)
            .filter_map(|(&bytes, k)| k.is_none_or(|key| !known.contains_key(&key)).then_some(bytes))
            .collect();
        let fresh = if missing.is_empty() { Vec::new() } else { run(&missing)? };
        let mut rest = fresh.as_slice();
        let mut names = Vec::new();
        let mut additions = Vec::new();
        for key in &keys.members {
            let data = if let Some(data) = key.as_ref().and_then(|k| known.get(k)) {
                *data
            } else {
                let bytes = record(&mut rest).ok_or_else(|| anyhow::anyhow!("truncated C2 index"))?;
                if let Some(k) = key {
                    additions.extend_from_slice(k);
                    additions.extend_from_slice(bytes);
                    // Repeated missing keys still consume one reply per request.
                }
                bytes
            };
            names.extend_from_slice(data);
        }
        anyhow::ensure!(rest.is_empty(), "trailing C2 index");
        if !additions.is_empty() {
            let mut update = Vec::new();
            let target = if prior.len() >= 16384 && additions.len() + delta.len() <= prior.len() / 8 {
                update.extend_from_slice(&delta);
                update.extend_from_slice(&additions);
                &overlay
            } else {
                let mut records = names.as_slice();
                for key in &keys.members {
                    let data = record(&mut records).ok_or_else(|| anyhow::anyhow!("invalid C2 index"))?;
                    if let Some(k) = key {
                        update.extend_from_slice(k);
                        update.extend_from_slice(data);
                    }
                }
                if !delta.is_empty() {
                    let _ = overlay.save(self.output, &[]);
                }
                &artifact
            };
            if target.save(self.output, &update).is_ok() {
                self.index_written.set(self.index_written.get() + update.len() + 40);
            }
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
    fn overlay_bounds_a_small_edit_and_rejects_a_torn_update() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("app");
        let link = |inputs: &[&[u8]]| {
            let cache = Cache::new(&path, None, 0x8664, true);
            let compiler = Compiler { key: [1; 16], path: path.clone(), version: None };
            assert!(cache.state.set(Some((path.clone(), compiler))).is_ok());
            let names =
                cache.index(inputs, |_, _, missing| Ok(missing.iter().flat_map(|v| [v[0], 0, 0]).collect())).unwrap();
            assert_eq!(names, inputs.iter().flat_map(|v| [v[0], 0, 0]).collect::<Vec<_>>());
            cache.index_written.get()
        };
        let (a, b) = (ir(1), ir(2));
        let mut rows = vec![a.as_slice(); 1024];
        assert_eq!(link(&rows), 1024 * 19 + 40);
        rows[11] = &b;
        assert_eq!(link(&rows), 59);
        rows.reverse();
        assert_eq!(link(&rows[1..]), 0);
        let delta = path.with_added_extension("c2idx.0.delta");
        fs::OpenOptions::new().write(true).open(delta).unwrap().set_len(43).unwrap();
        assert_eq!(link(&rows), 59);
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
        for _ in 0..2 {
            assert_eq!(link(1, &[&a, b"unknown", &b]), "pe-c2-index-worker");
            assert_eq!(calls.get(), 1);
        }
        fs::write(&file, b"unrelated file").unwrap();
        assert_eq!(link(1, inputs), "pe-c2-index-worker");
        assert_eq!(fs::read(file).unwrap(), b"unrelated file");
    }
}
