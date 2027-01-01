//! A verified compiler selection can avoid compiler initialization. Keep
//! only requests in the persistent cache. All answers come from this link.
use crate::cache::{Artifact, Cache};
use anyhow::{Result, ensure};
use bald_c2_inputs::resolver::{Generated, Originals, Resolver};
use bald_c2_symbols::reuse::Fingerprint;
use bald_failure::Failure;
use std::collections::VecDeque;
use std::path::Path;

pub struct Session<'a, R> {
    pub resolver: &'a mut R,
    artifact: Option<Artifact>,
    answers: VecDeque<(Vec<u8>, Result<Vec<u8>>)>,
    recorded: Vec<u8>,
    prior: Option<([u8; 16], Vec<u8>)>,
}

impl<'a, R: Resolver> Session<'a, R> {
    pub fn start(resolver: &'a mut R, cache: &Cache<'_>, enabled: bool, manifest: &[u8]) -> Self {
        let artifact = enabled.then(|| cache.selection()).flatten();
        let mut session = Self { resolver, artifact, answers: VecDeque::new(), recorded: Vec::new(), prior: None };
        session.prior = session.probe(cache, manifest);
        session
    }

    fn probe(&mut self, cache: &Cache<'_>, manifest: &[u8]) -> Option<([u8; 16], Vec<u8>)> {
        let trace = self.artifact.as_ref()?.read()?;
        let (version, trace) = trace.split_at_checked(8)?;
        let version = std::array::from_fn(|i| u16::from_le_bytes([version[2 * i], version[2 * i + 1]]));
        let inputs = bald_c2_inputs::Inputs::parse(manifest).ok()?;
        let dll = cache.compiler_path(version)?;
        Fingerprint::start(&inputs, version, dll, manifest).with_pdb_cache(cache.pdb_cache()).replay(
            version,
            trace,
            self.resolver,
            &mut self.answers,
        )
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

    pub fn save(self, output: &Path) -> Result<(), Failure> {
        if self.recorded.is_empty() {
            return Err(Failure::Unproven);
        }
        self.artifact.ok_or(Failure::Unproven)?.save(output, &self.recorded)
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
        self.artifact.as_ref().map(|_| &mut self.recorded)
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
    use std::fs;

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
        let cache = Cache::new(&path, Some("0"), 0x8664, true);
        let mut session = Session::start(&mut search, &cache, false, manifest);
        session.artifact = Some(Artifact::selection(path.clone(), [1; 16]));
        let mut hash = start(version);
        hash.record(version);
        for request in [b"L", b"P"] {
            hash.library(request, &session.libraries(request).unwrap());
        }
        let graph = Graph::new(&inputs, false).unwrap();
        assert!(!hash.lookup(&mut session, &graph, false, b"selected").unwrap());
        session.save(&path).unwrap();
        let artifact = Artifact::selection(path.clone(), [1; 16]);
        let trace = artifact.read().unwrap()[8..].to_vec();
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
        let cache = Cache::new(&path, Some("0"), 0x8664, true);
        let mut session = Session::start(&mut search, &cache, false, manifest);
        assert!(start(version).replay(version, &trace, session.resolver, &mut session.answers).is_none());
        assert_eq!(session.resolver.queries, 1);
        assert_eq!(session.libraries(b"L").unwrap(), [1]);
        assert_eq!(session.resolver.queries, 1);
        assert_eq!(session.libraries(b"P").unwrap(), [1]);
        assert_eq!(session.resolver.queries, 2);

        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert!(artifact.read().is_none());
        fs::write(&path, b"unrelated data").unwrap();
        session.artifact = Some(Artifact::selection(path.clone(), [1; 16]));
        session.recorded = trace;
        assert!(session.save(&path).is_err());
        assert_eq!(fs::read(&path).unwrap(), b"unrelated data");
    }
}
