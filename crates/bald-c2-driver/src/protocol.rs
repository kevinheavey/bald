//! Handle library requests from the companion without routing diagnostics
//! through the binary manifest protocol.
use anyhow::{Context, Result};
use bald_c2_inputs::resolver::Resolver;
use std::fs;
use std::io::{BufRead, Write};
use std::path::Path;
use std::process::{Command, Output, Stdio};

pub(super) fn run(dir: &Path, cmd: &mut Command, resolver: &mut dyn Resolver) -> Result<Output> {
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
