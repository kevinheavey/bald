//! A verified compiler selection can avoid compiler initialization. Keep
//! only requests in the persistent cache. All answers come from this link.
use anyhow::{Result, ensure};
use bald_c2_inputs::resolver::{Generated, Originals, Resolver};
use bald_c2_symbols::reuse::Fingerprint;
use std::collections::VecDeque;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

const MAGIC: &[u8; 8] = b"BC2SEL01";

fn path(output: &Path) -> Option<PathBuf> {
    let mut path = match bald_env::cache(None, false) {
        bald_env::CacheMode::Disabled => return None,
        bald_env::CacheMode::Default => bald_default_cache::default_cache_path(output)?,
        bald_env::CacheMode::Path(path) => path,
    };
    path.add_extension("c2sel");
    Some(path)
}

fn read(path: &Path) -> Option<Vec<u8>> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.len() > u64::from(u32::MAX) {
        return None;
    }
    let mut file = fs::File::open(path).ok()?;
    let mut header = [0; 24];
    file.read_exact(&mut header).ok()?;
    if &header[..8] != MAGIC {
        return None;
    }
    let mut body = Vec::new();
    file.read_to_end(&mut body).ok()?;
    (header[8..] == XxHash3_128::oneshot(&body).to_le_bytes()).then_some(body)
}

fn version(machine: u16, dll: &Path) -> Option<[u16; 4]> {
    #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        Some(crate::verify::check(dll, machine).ok()?.1)
    }
    #[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
    {
        let _ = (machine, dll);
        None
    }
}

pub struct Session<'a, R> {
    pub resolver: &'a mut R,
    path: Option<PathBuf>,
    answers: VecDeque<(Vec<u8>, Result<Vec<u8>>)>,
    recorded: Vec<u8>,
    prior: Option<([u8; 16], Vec<u8>)>,
}

impl<'a, R: Resolver> Session<'a, R> {
    pub fn start(resolver: &'a mut R, output: &Path, enabled: bool, manifest: &[u8]) -> Self {
        let path = (enabled && cfg!(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))
            .then(|| path(output))
            .flatten();
        let mut session = Self { resolver, path, answers: VecDeque::new(), recorded: Vec::new(), prior: None };
        session.prior = session.probe(manifest);
        session
    }

    fn probe(&mut self, manifest: &[u8]) -> Option<([u8; 16], Vec<u8>)> {
        let trace = read(self.path.as_ref()?)?;
        let inputs = bald_c2_inputs::Inputs::parse(manifest).ok()?;
        let dll = crate::compiler(inputs.machine).ok()?;
        let version = version(inputs.machine, &dll)?;
        Fingerprint::start(&inputs, version, &dll, manifest).replay(version, &trace, self.resolver, &mut self.answers)
    }

    pub fn key(&self) -> Option<[u8; 16]> {
        self.prior.as_ref().map(|p| p.0)
    }

    pub fn hit(&mut self, phase: &mut dyn FnMut(&'static str)) -> Result<Option<Generated>> {
        let Some((key, selection)) = self.prior.take() else { return Ok(None) };
        let mut request = vec![b'K'];
        request.extend_from_slice(&key);
        let reply = self.resolver.libraries(&request)?;
        if reply == [0] {
            self.answers.push_back((request, Ok(reply)));
            return Ok(None);
        }
        ensure!(reply == [1], "invalid C2 replay response");
        phase("pe-c2-replay");
        phase("pe-c2-reuse");
        println!("Bald reused the unchanged MSVC LTCG object");
        Ok(Some(Generated { selection, object: None, owners: Vec::new() }))
    }

    pub fn save(self, output: &Path) -> Option<()> {
        let path = self.path?;
        if self.recorded.is_empty() {
            return None;
        }
        let exists = match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_file() => {
                let mut magic = [0; 8];
                fs::File::open(&path).ok()?.read_exact(&mut magic).ok()?;
                if &magic != MAGIC {
                    return None;
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            _ => return None,
        };
        if !exists {
            bald_default_cache::prepare_cache_directory(&path, output);
        }
        let mut temp = tempfile::NamedTempFile::new_in(path.parent()?).ok()?;
        temp.write_all(MAGIC).ok()?;
        temp.write_all(&XxHash3_128::oneshot(&self.recorded).to_le_bytes()).ok()?;
        temp.write_all(&self.recorded).ok()?;
        if exists {
            temp.persist(path).ok()?;
        } else {
            temp.persist_noclobber(path).ok()?;
        }
        Some(())
    }
}

impl<R: Resolver> Resolver for Session<'_, R> {
    fn originals(&self) -> Option<Originals<'_>> {
        self.resolver.originals()
    }

    fn stage_companion(&mut self, dir: &Path) -> Result<()> {
        self.resolver.stage_companion(dir)
    }

    fn transcript(&mut self) -> Option<&mut Vec<u8>> {
        self.path.as_ref().map(|_| &mut self.recorded)
    }

    fn libraries(&mut self, request: &[u8]) -> Result<Vec<u8>> {
        // A late miss must not load libraries or apply directives twice.
        if let Some((expected, answer)) = self.answers.pop_front() {
            ensure!(request == expected, "C2 library selection changed during replay");
            return answer;
        }
        self.resolver.libraries(request)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_c2_inputs::{Graph, Inputs};

    #[derive(Default)]
    struct Search {
        changed: bool,
        queries: usize,
        key: Vec<u8>,
    }

    impl Resolver for Search {
        fn originals(&self) -> Option<Originals<'_>> {
            None
        }
        fn stage_companion(&mut self, _: &Path) -> Result<()> {
            unreachable!()
        }
        fn libraries(&mut self, request: &[u8]) -> Result<Vec<u8>> {
            self.queries += 1;
            match request {
                b"L" => Ok(vec![u8::from(self.changed)]),
                b"P" => Ok(vec![1]),
                [b'K', key @ ..] => {
                    self.key = key.to_vec();
                    Ok(vec![0])
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn current_library_responses_gate_later_requests_and_the_final_key() {
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("out.c2sel");
        let manifest = b"BC26\x64\x86\0\x02!";
        let inputs = Inputs::parse(manifest).unwrap();
        let version = [19, 44, 35230, 0];
        let start = |version| Fingerprint::start(&inputs, version, Path::new("c2.dll"), manifest);
        let mut search = Search::default();
        let mut session = Session::start(&mut search, &path, false, manifest);
        session.path = Some(path.clone());
        let mut hash = start(version);
        hash.record();
        for request in [b"L", b"P"] {
            hash.library(request, &session.libraries(request).unwrap());
        }
        let graph = Graph::new(&inputs, false).unwrap();
        assert!(!hash.lookup(&mut session, &graph, false, b"selected").unwrap());
        session.save(&path).unwrap();
        let trace = read(&path).unwrap();
        let mut answers = VecDeque::new();
        let key = search.key.clone();
        search.queries = 0;
        assert!(start([19, 52, 37032, 0]).replay(version, &trace, &mut search, &mut answers).is_none());
        assert_eq!(search.queries, 0);
        let hit = start(version).replay(version, &trace, &mut search, &mut answers).unwrap();
        assert_eq!(hit.0.as_slice(), key);
        assert_eq!(hit.1, b"selected");
        assert_eq!(search.queries, 2);

        let mut search = Search { changed: true, ..Search::default() };
        let mut session = Session::start(&mut search, &path, false, manifest);
        assert!(start(version).replay(version, &trace, session.resolver, &mut session.answers).is_none());
        assert_eq!(session.resolver.queries, 1);
        assert_eq!(session.libraries(b"L").unwrap(), [1]);
        assert_eq!(session.resolver.queries, 1);
        assert_eq!(session.libraries(b"P").unwrap(), [1]);
        assert_eq!(session.resolver.queries, 2);

        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert!(read(&path).is_none());
        fs::write(&path, b"unrelated data").unwrap();
        session.path = Some(path.clone());
        session.recorded = trace;
        assert!(session.save(&path).is_none());
        assert_eq!(fs::read(&path).unwrap(), b"unrelated data");
    }
}
