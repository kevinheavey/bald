use bald_validate_invocation::Icf;
use bald_validate_pie::Mode;
use std::{ffi::OsString, path::PathBuf};

const USAGE: &str = "bald-validate [--json] [--gc-sections] [--stripped] [--emit-relocs] [--icf=safe|--icf=all [--keep-unique=NAME]...] [--reserved|--replaced [--history TSV]] [--pie|--pie-relr] [--text ADDR] [--data ADDR] IMAGE OBJECT...\nbald-validate [--json] --invocation DRIVER LINKER-ARG...\nbald-validate [--json] --replay-capture DIR SHA256 [--after DIR SHA256]...\nbald-validate [--json] --relocatable IMAGE OBJECT...";

#[derive(Default)]
pub struct Raw {
    pub relocatable: bool,
    pub history: Option<PathBuf>,
    pub paths: Vec<PathBuf>,
    pub text: Option<u64>,
    pub data: Option<u64>,
    pub icf: Option<Icf>,
    pub unique: Vec<String>,
    pub gc_sections: bool,
    pub stripped: bool,
    pub emit_relocs: bool,
    pub replaced: bool,
    pub reserved: bool,
    pub pie: Option<Mode>,
}

impl Raw {
    pub fn parse(
        mut args: impl Iterator<Item = OsString>,
        relocatable: bool,
        address: impl Fn(Option<OsString>) -> Result<u64, String>,
    ) -> Result<Option<Self>, String> {
        let mut options = Self { relocatable, ..Self::default() };
        let mut unique = Vec::new();
        let mut paths = Vec::new();
        let mut history = None;
        while let Some(arg) = args.next() {
            match arg.to_str() {
                Some("--help") => {
                    println!("{USAGE}");
                    return Ok(None);
                }
                Some(s) if relocatable && s.starts_with('-') && s != "--" => return Err(USAGE.into()),
                Some("--history") if history.is_none() => history = Some(PathBuf::from(args.next().ok_or(USAGE)?)),
                Some("--pie") if options.pie.is_none() => options.pie = Some(Mode::Rela),
                Some("--pie-relr") if options.pie.is_none() => options.pie = Some(Mode::Relr),
                Some("--emit-relocs") => options.emit_relocs = true,
                Some("--icf=safe") if options.icf.is_none() => options.icf = Some(Icf::Safe),
                Some("--icf=all") if options.icf.is_none() => options.icf = Some(Icf::All),
                Some(s)
                    if let Some(name) = s.strip_prefix("--keep-unique=")
                        && !name.is_empty() =>
                {
                    unique.push(name.to_owned())
                }
                Some("--gc-sections") => options.gc_sections = true,
                Some("--replaced") => options.replaced = true,
                Some("--reserved") => options.reserved = true,
                Some("--stripped") => options.stripped = true,
                Some("--text") => options.text = Some(address(args.next())?),
                Some("--data") => options.data = Some(address(args.next())?),
                Some("--") => {
                    paths.extend(args.map(PathBuf::from));
                    break;
                }
                Some(s) if s.starts_with('-') => return Err(USAGE.into()),
                _ => paths.push(PathBuf::from(arg)),
            }
        }

        if paths.len() < 2 {
            return Err(USAGE.into());
        }
        Ok(Some(Self { history, unique, paths, ..options }))
    }
}

pub fn invocation(args: &[OsString]) -> Result<(bald_validate_invocation::Invocation, Vec<u8>), super::Failure> {
    use super::Failure;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let invocation = match bald_validate_invocation::capture(&cwd, args) {
        Ok(command) => command,
        Err(bald_validate_invocation::Error::Unsupported(reason)) => return Err(Failure::Unsupported(reason)),
        Err(e) => return Err(e.to_string().into()),
    };
    let image = std::fs::read(&invocation.output).map_err(|e| format!("{}: {e}", invocation.output.display()))?;
    Ok((invocation, image))
}
