//! Handle library requests from the companion without routing diagnostics
//! through the binary manifest protocol.
use anyhow::{Context, Result};
use bald_c2_inputs::resolver::Resolver;
use std::fs;
use std::io::{BufRead, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Output, Stdio};

/// The companion's output, which ends when the companion does.
struct Stdout {
    pipe: ChildStdout,
    #[cfg(target_os = "linux")]
    exit: Option<bald_process_lifetime::child::Exit>,
}
impl Stdout {
    fn of(child: &mut Child) -> Option<Self> {
        Some(Self {
            pipe: child.stdout.take()?,
            #[cfg(target_os = "linux")]
            exit: bald_process_lifetime::child::Exit::of(child.id()),
        })
    }
}
impl Read for Stdout {
    fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
        #[cfg(target_os = "linux")]
        if let Some(exit) = &self.exit
            && !exit.or_readable(&self.pipe)?
        {
            return Ok(0);
        }
        self.pipe.read(buffer)
    }
}

pub(super) fn run(dir: &Path, cmd: &mut Command, resolver: &mut dyn Resolver) -> Result<Output> {
    let trace = dir.join("trace.c2");
    let record = resolver.transcript().is_some() && fs::File::create(&trace).is_ok();
    let errors = dir.join("stderr.c2");
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(fs::File::create(&errors)?).spawn()?;
    let mut stdout = Vec::new();
    let mut serve = || -> Result<()> {
        let mut input = std::io::BufReader::new(Stdout::of(&mut child).context("C2 stdout")?);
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
    if record
        && status.success()
        && let Some(output) = resolver.transcript()
    {
        *output = fs::read(trace).unwrap_or_default();
    }
    Ok(Output { status, stdout, stderr: fs::read(errors)? })
}
