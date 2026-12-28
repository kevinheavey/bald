//! Reuse an untouched release IOBJ only after selecting the current
//! modules. The compiler, command line, library walk and /GL contents can
//! all change independently of the names in the previous symbol table.
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::Resolver;
use bald_c2_inputs::{Graph, Inputs, Unit};
use std::path::Path;
use twox_hash::XxHash3_128;

// C2 writes major, minor and build to the IPDB, but writes zero for
// revision even on 19.35.32217.1 and 19.37.32826.1. The deterministic
// IOBJ timestamp (-tsiobj) carries that last component in both files.
pub fn compatible_ipdb(path: &Path, version: [u16; 4]) -> bool {
    use std::io::Read;
    let mut header = [0; 24];
    std::fs::File::open(path).and_then(|mut f| f.read_exact(&mut header)).is_ok() && compatible_header(&header, version)
}

fn compatible_header(header: &[u8; 24], version: [u16; 4]) -> bool {
    header[..4] == 0x7f512e48u32.to_le_bytes()
        && header[8..12] == (0x10000 | u32::from(version[3])).to_le_bytes()
        && header[12..].as_chunks::<4>().0.iter().zip(version).all(|(a, b)| *a == u32::from(b).to_le_bytes())
}

#[derive(Default)]
pub struct Fingerprint(Option<Box<XxHash3_128>>);

fn field(hash: &mut XxHash3_128, tag: u8, bytes: &[u8]) {
    hash.write(&[tag]);
    hash.write(&(bytes.len() as u64).to_le_bytes());
    hash.write(bytes);
}

impl Fingerprint {
    pub fn start(inputs: &Inputs, version: [u16; 4], dll: &Path, manifest: &[u8]) -> Self {
        // Profile use has a separate object cache. Training must always
        // generate instrumentation and write the requested database.
        let profile_use = inputs.profile.as_ref().is_some_and(|(mode, _)| !mode.training());
        if !(inputs.incremental || profile_use) || !inputs.omit_types || inputs.debug {
            return Self::default();
        }
        let mut hash = Box::new(XxHash3_128::new());
        // Bump when the lowering of a given selection or the ABI changes.
        hash.write(b"Bald C2 release v2");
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
        Self(Some(hash))
    }

    /// Hash the selected payload, not the enclosing archive. A type server
    /// or unknown producer introduces dependencies outside the IR file.
    pub fn module(&mut self, unit: &Unit, input: &[u8], type_server: bool) -> Result<()> {
        let Some(hash) = &mut self.0 else { return Ok(()) };
        if type_server {
            self.0 = None;
            return Ok(());
        }
        let data =
            input.get(unit.offset as usize..).and_then(|s| s.get(..unit.size as usize)).context("invalid IR range")?;
        hash.write(b"G");
        hash.write(&unit.input.to_le_bytes());
        hash.write(&unit.offset.to_le_bytes());
        field(hash, b'I', data);
        Ok(())
    }

    pub fn library(&mut self, request: &[u8], response: &[u8]) {
        if let Some(hash) = &mut self.0 {
            field(hash, b'Q', request);
            field(hash, b'A', response);
        }
    }

    pub fn lookup(self, resolver: &mut dyn Resolver, graph: &Graph, gc: bool, selection: &[u8]) -> Result<bool> {
        let Some(mut hash) = self.0 else { return Ok(false) };
        hash.write(&[b'F', u8::from(gc), u8::from(graph.throwing_new)]);
        for name in &graph.external {
            field(&mut hash, b'E', name);
        }
        field(&mut hash, b'S', selection);
        let mut request = [b'K'; 17];
        request[1..].copy_from_slice(&hash.finish_128().to_le_bytes());
        let reply = resolver.libraries(&request)?;
        ensure!(matches!(reply.as_slice(), [0 | 1]), "invalid prior C2 object response");
        Ok(reply[0] == 1)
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
