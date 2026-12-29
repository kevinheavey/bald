//! Ask the PE driver to resolve the selected units' library directives.
//! File names, search rules and the virtual filesystem stay with the driver.
//! The Wine and validated patch companions share the same protocol.
use anyhow::{Result, ensure};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// Generated in memory by the Windows backend. Only the companion
/// needs to exchange the optional files in a private link directory.
pub struct Generated {
    pub selection: Vec<u8>,
    pub object: Option<Vec<u8>>,
    pub owners: Vec<u8>,
}

impl Generated {
    pub fn write(self, dir: &Path) -> Result<()> {
        if !self.selection.is_empty() {
            fs::write(dir.join("selected.c2"), self.selection)?;
        }
        if !self.owners.is_empty() {
            fs::write(dir.join("owners.c2"), self.owners)?;
        }
        if let Some(object) = self.object {
            fs::write(dir.join("generated.iobj"), object)?;
        }
        Ok(())
    }
    pub fn read(dir: &Path) -> Result<Self> {
        let read = |name| match fs::read(dir.join(name)) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        };
        Ok(Generated {
            selection: read("selected.c2")?.unwrap_or_default(),
            object: read("generated.iobj")?,
            owners: read("owners.c2")?.unwrap_or_default(),
        })
    }
}

#[derive(Clone, Copy)]
pub struct Originals<'a> {
    pub bytes: &'a [&'a [u8]],
    /// Absent when the loader used a virtual filesystem or remapped paths.
    pub paths: Option<&'a [PathBuf]>,
}

pub trait Resolver {
    fn transcript(&mut self) -> Option<&mut Vec<u8>> {
        None
    }
    fn originals(&self) -> Option<Originals<'_>>;
    fn stage_companion(&mut self, dir: &Path) -> Result<()>;
    fn libraries(&mut self, directives: &[u8]) -> Result<Vec<u8>>;
}

/// Binary requests, responses and optional trace stay in the private work directory.
pub struct Companion<'a>(pub &'a Path, pub Option<Vec<u8>>);

impl Resolver for Companion<'_> {
    fn transcript(&mut self) -> Option<&mut Vec<u8>> {
        self.1.as_mut()
    }
    fn originals(&self) -> Option<Originals<'_>> {
        None
    }

    fn stage_companion(&mut self, _: &Path) -> Result<()> {
        anyhow::bail!("a C2 companion cannot launch another companion")
    }

    fn libraries(&mut self, directives: &[u8]) -> Result<Vec<u8>> {
        fs::write(self.0.join("request.c2"), directives)?;
        let mut out = std::io::stdout().lock();
        out.write_all(b"\nBC26-request\n")?;
        out.flush()?;
        let mut ack = [0];
        std::io::stdin().read_exact(&mut ack)?;
        ensure!(ack[0] == b'+', "missing C2 library response");
        Ok(fs::read(self.0.join("response.c2"))?)
    }
}
