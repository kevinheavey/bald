//! Ask the PE driver to resolve the selected units' library directives.
//! File names, search rules and the virtual filesystem stay with the driver.
//! The Wine and validated patch companions share the same protocol.
use anyhow::{Context, Result, ensure};
use std::fs;
use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

#[derive(Clone, Copy)]
pub struct Originals<'a> {
    pub bytes: &'a [&'a [u8]],
    /// Absent when the loader used a virtual filesystem or remapped paths.
    pub paths: Option<&'a [PathBuf]>,
}

pub trait Resolver {
    fn originals(&self) -> Option<Originals<'_>>;
    fn stage_companion(&mut self, dir: &Path) -> Result<()>;
    fn libraries(&mut self, directives: &[u8]) -> Result<Vec<u8>>;
}

/// Request and response files live in the private directory alongside
/// inputs.c2. Keep arbitrary names and binary manifests out of text pipes.
pub struct Companion<'a>(pub &'a Path);

impl Resolver for Companion<'_> {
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

pub fn run(dir: &Path, cmd: &mut Command, resolver: &mut dyn Resolver) -> Result<Output> {
    let errors = dir.join("stderr.c2");
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(fs::File::create(&errors)?).spawn()?;
    let mut stdout = Vec::new();
    let mut serve = || -> Result<()> {
        let mut input = std::io::BufReader::new(child.stdout.take().context("C2 stdout")?);
        let mut output = child.stdin.take().context("C2 stdin")?;
        let mut line = Vec::new();
        while input.read_until(b'\n', &mut line)? != 0 {
            if line.trim_ascii() == b"BC26-request" {
                // The protocol writes an extra newline so earlier
                // compiler diagnostics cannot join the request marker.
                if stdout.last() == Some(&b'\n') {
                    stdout.pop();
                }
                let request = fs::read(dir.join("request.c2"))?;
                let manifest = resolver.libraries(&request)?;
                fs::write(dir.join("response.c2"), manifest)?;
                output.write_all(b"+")?;
            } else {
                stdout.extend_from_slice(&line);
            }
            line.clear();
        }
        Ok(())
    };
    if let Err(e) = serve() {
        let _ = child.kill();
        let _ = child.wait();
        return Err(e);
    }
    let status = child.wait()?;
    Ok(Output { status, stdout, stderr: fs::read(errors)? })
}
