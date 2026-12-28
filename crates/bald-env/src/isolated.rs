//! Control data for a library call sent to a one-shot Bald process.
use crate::Var;
use std::ffi::OsString;
use std::io::{self, Write as _};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::Command;

// Keeping the marker outside the linker arguments also makes an older child
// reject the request instead of silently ignoring its format or worker limit.
pub const HEADER: &str = "--bald-internal-link-v3";
pub const RESULT_HEADER: &[u8] = b"bald-link-result\0";

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Elf,
    Macho,
    Coff,
    Wasm,
}

impl Target {
    pub fn driver(self) -> &'static str {
        match self {
            Self::Elf => "ld.lld",
            Self::Macho => "ld64.lld",
            Self::Coff => "lld-link",
            Self::Wasm => "wasm-ld",
        }
    }
}

pub struct Request {
    pub target: Target,
    pub maximum: Option<NonZeroUsize>,
    /// Argument-based callers supply their own program and expanded argv.
    pub program: Option<OsString>,
    pub result: PathBuf,
}

impl Request {
    pub fn send(&self, command: &mut Command) {
        let target = self.target.driver();
        let maximum = self.maximum.map_or(0, NonZeroUsize::get);
        command
            .arg(HEADER)
            .env(Var::InternalLinkRequest.name(), format!("{target}:{maximum}"))
            .env(Var::InternalLinkResult.name(), &self.result);
        let variable = Var::InternalLinkProgram.name();
        if let Some(program) = &self.program {
            command.env(variable, program);
        } else {
            command.env_remove(variable);
        }
    }

    pub fn receive() -> Option<Self> {
        let data = crate::get(Var::InternalLinkRequest)?;
        let (target, maximum) = data.to_str()?.split_once(':')?;
        let target = match target {
            "ld.lld" => Target::Elf,
            "ld64.lld" => Target::Macho,
            "lld-link" => Target::Coff,
            "wasm-ld" => Target::Wasm,
            _ => return None,
        };
        let result = PathBuf::from(crate::get(Var::InternalLinkResult)?);
        if !result.is_absolute() {
            return None;
        }
        Some(Self {
            target,
            maximum: NonZeroUsize::new(maximum.parse().ok()?),
            program: crate::get(Var::InternalLinkProgram),
            result,
        })
    }
}

/// The file that takes this process's outcome, if a request started it. A
/// child of such a process inherits the variables, but not the header.
pub fn outcome() -> Option<PathBuf> {
    let request = Request::receive()?;
    std::env::args_os().nth(1).is_some_and(|argument| argument == HEADER).then_some(request.result)
}

/// Report success to `outcome`, if this process has one.
pub fn complete(outcome: Option<&Path>) -> io::Result<()> {
    outcome.map_or(Ok(()), |outcome| record(outcome, "ok", &[]))
}

pub fn record(outcome: &Path, kind: &str, message: &[u8]) -> io::Result<()> {
    let length = (message.len() as u64).to_le_bytes();
    let record = [RESULT_HEADER, kind.as_bytes(), b"\0", &length, message].concat();
    std::fs::File::create_new(outcome)?.write_all(&record)
}
