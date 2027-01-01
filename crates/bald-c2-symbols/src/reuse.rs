//! Reuse a verified C2 object only after selecting the current
//! modules. The compiler, command line, library walk and /GL contents can
//! all change independently of the names in the previous symbol table.
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::Resolver;
use bald_c2_inputs::{Graph, Inputs, Unit};
use bald_failure::Failure;
use std::path::Path;
use twox_hash::XxHash3_128;

// C2 writes major, minor and build to the IPDB, but writes zero for
// revision even on 19.35.32217.1 and 19.37.32826.1. The deterministic
// IOBJ timestamp (-tsiobj) carries that last component in both files.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn compatible_ipdb(path: &Path, version: [u16; 4]) -> bool {
    use std::io::Read;
    let mut header = [0; 24];
    std::fs::File::open(path).and_then(|mut f| f.read_exact(&mut header)).is_ok() && compatible_header(&header, version)
}

#[cfg(any(test, all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn compatible_header(header: &[u8; 24], version: [u16; 4]) -> bool {
    header[..4] == 0x7f512e48u32.to_le_bytes()
        && header[8..12] == (0x10000 | u32::from(version[3])).to_le_bytes()
        && header[12..].as_chunks::<4>().0.iter().zip(version).all(|(a, b)| *a == u32::from(b).to_le_bytes())
}

#[derive(Clone, Default)]
pub struct PdbCache {
    base: Option<std::path::PathBuf>,
    reads: Option<std::sync::Arc<std::sync::atomic::AtomicU64>>,
}
impl PdbCache {
    pub fn new(base: &Path, reads: std::sync::Arc<std::sync::atomic::AtomicU64>) -> Self {
        Self { base: Some(base.to_owned()), reads: Some(reads) }
    }
}
#[derive(Default)]
struct Servers {
    files: rustc_hash::FxHashMap<std::path::PathBuf, (std::fs::File, [u8; 16])>,
    cache: PdbCache,
}

#[derive(Default)]
pub struct Fingerprint {
    trace: Option<Vec<u8>>,
    hash: Option<Box<XxHash3_128>>,
    servers: Servers,
}

// Hash a shared compiler PDB only once per link. Restrict the cache to
// absolute PDBs on local volumes. Keep the read guard through
// code generation so a writer cannot change the bytes behind this key.
fn pin_server(servers: &mut Servers, hash: &mut XxHash3_128, data: &[u8]) -> Result<(), Failure> {
    use std::io::Read;
    let path = Path::new(bald_c2_inputs::producer::compiler_pdb(data).ok_or(Failure::Unproven)?);
    #[cfg(unix)]
    let mapped = bald_c2_artifacts::wine::Drives::current().host(path).ok_or(Failure::Unproven)?;
    #[cfg(unix)]
    let path = mapped.as_path();
    if let Some((_, digest)) = servers.files.get(path) {
        hash.write(digest);
        return Ok(());
    }
    if !path.is_absolute() || !path.extension().ok_or(Failure::Unproven)?.eq_ignore_ascii_case("pdb") {
        return Err(Failure::Unproven);
    }
    #[cfg(windows)]
    if !matches!(path.components().next(), Some(std::path::Component::Prefix(p)) if matches!(p.kind(), std::path::Prefix::Disk(_)))
    {
        return Err(Failure::Unproven);
    }
    let mut options = std::fs::File::options();
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.share_mode(1);
    }
    let mut file = options.read(true).open(path).map_err(|_| Failure::Io)?;
    #[cfg(windows)]
    if !bald_output_windows_map::on_local_volume(&file) {
        return Err(Failure::Unproven);
    }
    let meta = file.metadata().map_err(|_| Failure::Io)?;
    if !meta.is_file() || meta.len() == 0 {
        return Err(Failure::Unproven);
    }
    let role = servers
        .cache
        .base
        .as_ref()
        .map(|_| format!("c2pdb.{:032x}", XxHash3_128::oneshot(path.as_os_str().as_encoded_bytes())));
    let digest = bald_c2_artifacts::memo(
        &mut file,
        servers.cache.base.as_deref(),
        role.as_deref().unwrap_or_default(),
        |file| {
            if let Some(counter) = &servers.cache.reads {
                counter.fetch_add(meta.len(), std::sync::atomic::Ordering::Relaxed);
            }
            let mut content = XxHash3_128::new();
            content.write(&meta.len().to_le_bytes());
            let mut block = vec![0; 256 * 1024];
            let mut left = meta.len();
            while left != 0 {
                let len = left.min(block.len() as u64) as usize;
                file.read_exact(&mut block[..len]).ok()?;
                content.write(&block[..len]);
                left -= len as u64;
            }
            Some(content.finish_128().to_le_bytes())
        },
    )
    .ok_or(Failure::Unproven)?;
    hash.write(&digest);
    servers.files.insert(path.to_owned(), (file, digest));
    Ok(())
}

fn field(hash: &mut XxHash3_128, tag: u8, bytes: &[u8]) {
    hash.write(&[tag]);
    hash.write(&(bytes.len() as u64).to_le_bytes());
    hash.write(bytes);
}

/// Keep shared compiler PDBs pinned until the indexing worker returns.
/// Length prefixes distinguish different partitions of the same bytes.
pub struct IndexKey {
    pub members: Vec<Option<[u8; 16]>>,
    _guards: Servers,
}

impl IndexKey {
    pub fn new(inputs: &[&[u8]], cache: PdbCache) -> Self {
        let mut members = Vec::with_capacity(inputs.len());
        let mut servers = Servers { cache, ..Default::default() };
        for data in inputs {
            let mut hash = XxHash3_128::new();
            use bald_c2_inputs::producer::{TypeSource, type_source};
            if type_source(data) != TypeSource::Embedded && pin_server(&mut servers, &mut hash, data).is_err() {
                members.push(None);
                continue;
            }
            field(&mut hash, b'I', data);
            members.push(Some(hash.finish_128().to_le_bytes()));
        }
        Self { members, _guards: servers }
    }
}

impl Fingerprint {
    pub fn with_pdb_cache(mut self, cache: PdbCache) -> Self {
        self.servers.cache = cache;
        self
    }
    pub fn start(inputs: &Inputs, version: [u16; 4], dll: &Path, manifest: &[u8]) -> Self {
        // Profile use has a separate object cache. Training must always
        // generate instrumentation and write the requested database.
        let profile_use = inputs.profile.as_ref().is_some_and(|(mode, _)| !mode.training());
        if inputs.profile.is_some() && !profile_use || !manifest.starts_with(b"BC26") {
            return Self::default();
        }
        let mut hash = Box::new(XxHash3_128::new());
        // Bump when the lowering of a given selection or the ABI changes.
        hash.write(b"Bald C2 release v3");
        if profile_use {
            hash.write(b"PGO initialization v3");
        }
        for word in version {
            hash.write(&word.to_le_bytes());
        }
        field(&mut hash, b'C', dll.as_os_str().as_encoded_bytes());
        // Progress reporting cannot change generated code. Normalize just
        // that bit, without copying an arbitrarily large archive manifest.
        if inputs.mode == bald_c2_inputs::Mode::Status {
            let Some((header, rest)) = manifest.split_first_chunk::<8>() else { return Self::default() };
            let mut header = *header;
            header[6] &= !(bald_c2_inputs::Mode::Status as u8);
            hash.write(b"M");
            hash.write(&(manifest.len() as u64).to_le_bytes());
            hash.write(&header);
            hash.write(rest);
        } else {
            field(&mut hash, b'M', manifest);
        }
        Self { hash: Some(hash), ..Self::default() }
    }

    pub fn record(&mut self, version: [u16; 4]) {
        self.trace = Some(version.into_iter().flat_map(u16::to_le_bytes).collect());
    }

    /// Hash the selected payload, not the enclosing archive. A type server
    /// or unknown producer introduces dependencies outside the IR file.
    pub fn module(&mut self, unit: &Unit, input: &[u8], type_server: bool) -> Result<()> {
        let Some(hash) = &mut self.hash else { return Ok(()) };
        let data =
            input.get(unit.offset as usize..).and_then(|s| s.get(..unit.size as usize)).context("invalid IR range")?;
        if type_server && pin_server(&mut self.servers, hash, data).is_err() {
            self.hash = None;
            self.servers.files.clear();
            return Ok(());
        }
        if let Some(trace) = &mut self.trace {
            trace.push(b'G');
            for word in [unit.input, unit.offset, unit.size] {
                trace.extend_from_slice(&word.to_le_bytes());
            }
        }
        hash.write(b"G");
        hash.write(&unit.input.to_le_bytes());
        hash.write(&unit.offset.to_le_bytes());
        field(hash, b'I', data);
        Ok(())
    }

    pub fn library(&mut self, request: &[u8], response: &[u8]) {
        if let Some(hash) = &mut self.hash {
            if let Some(trace) = &mut self.trace {
                trace.push(b'L');
                trace.extend_from_slice(&hash.finish_128().to_le_bytes());
                trace.extend_from_slice(&(request.len() as u64).to_le_bytes());
                trace.extend_from_slice(request);
            }
            field(hash, b'Q', request);
            field(hash, b'A', response);
        }
    }

    pub fn lookup(&mut self, resolver: &mut dyn Resolver, graph: &Graph, gc: bool, selection: &[u8]) -> Result<bool> {
        let Some(mut hash) = self.hash.take() else { return Ok(false) };
        if let Some(trace) = &mut self.trace {
            trace.push(b'F');
            trace.extend_from_slice(&hash.finish_128().to_le_bytes());
        }
        hash.write(&[b'F', u8::from(gc), u8::from(graph.throwing_new)]);
        for name in &graph.external {
            field(&mut hash, b'E', name);
        }
        field(&mut hash, b'S', selection);
        let mut request = [b'K'; 17];
        request[1..].copy_from_slice(&hash.finish_128().to_le_bytes());
        if let Some(mut trace) = self.trace.take()
            && let Some(output) = resolver.transcript()
        {
            trace.extend_from_slice(&request[1..]);
            trace.extend_from_slice(selection);
            *output = trace;
        }
        let reply = resolver.libraries(&request)?;
        ensure!(matches!(reply.as_slice(), [0 | 1]), "invalid prior C2 object response");
        Ok(reply[0] == 1)
    }
}

impl Fingerprint {
    /// Recompute every input to selection, in order. Only issue a resolver
    /// request once the prefix which produced it has been verified.
    pub fn replay(
        mut self,
        version: [u16; 4],
        mut trace: &[u8],
        resolver: &mut dyn Resolver,
        answers: &mut std::collections::VecDeque<(Vec<u8>, Result<Vec<u8>>)>,
    ) -> Option<([u8; 16], Vec<u8>)> {
        loop {
            let tag = trace.split_off_first()?;
            if *tag == b'G' {
                let mut word = || Some(u32::from_le_bytes(trace.split_off(..4)?.try_into().ok()?));
                let mut unit = Unit::default();
                unit.input = word()?;
                unit.offset = word()?;
                unit.size = word()?;
                let input = resolver.originals()?.bytes.get(unit.input as usize)?;
                let server = unit.check_producer(input, version).ok()?;
                self.module(&unit, input, server).ok()?;
                continue;
            }
            if self.hash.as_ref()?.finish_128().to_le_bytes() != trace.split_off(..16)? {
                return None;
            }
            match tag {
                b'L' => {
                    let len = u64::from_le_bytes(trace.split_off(..8)?.try_into().ok()?);
                    let request = trace.split_off(..usize::try_from(len).ok()?)?;
                    if !matches!(request.first(), Some(b'L' | b'P')) {
                        return None;
                    }
                    let response = resolver.libraries(request);
                    answers.push_back((request.to_vec(), response));
                    self.library(request, answers.back()?.1.as_ref().ok()?);
                }
                b'F' => return Some((trace.split_off(..16)?.try_into().ok()?, trace.to_vec())),
                _ => return None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn require_the_full_compiler_version_and_private_stamp() {
        let version = [19, 35, 32217, 1];
        let header = [0x7f512e48u32, 0, 0x10001, 19, 35, 32217].map(u32::to_le_bytes);
        let bytes: &[u8; 24] = header.as_flattened().try_into().unwrap();
        assert!(super::compatible_header(bytes, version));
        for i in 0..4 {
            let mut different = version;
            different[i] ^= 1;
            assert!(!super::compatible_header(bytes, different));
        }
        for i in [0, 10, 12, 16, 20] {
            let mut damaged = *bytes;
            damaged[i] ^= 1;
            assert!(!super::compatible_header(&damaged, version));
        }
    }
}
