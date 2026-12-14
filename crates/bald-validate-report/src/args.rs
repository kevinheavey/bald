use bald_validate_evidence::Options;
use bald_validate_invocation::{Driver, Icf};
use bald_validate_pie::Mode;
use std::{ffi::OsString, path::PathBuf};

fn address(word: Option<OsString>) -> Result<u64, String> {
    let Some(s) = word.as_deref().and_then(|v| v.to_str()) else {
        return Err("expected address".into());
    };
    match s.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => s.parse(),
    }
    .map_err(|_| format!("invalid address {s}"))
}

const USAGE: &str = "bald-validate [--json] [--driver=gnu|--driver=lld] [--build-id=STYLE] [--gc-sections] [--stripped] [--emit-relocs] [--icf=safe|--icf=all [--keep-unique=NAME]...] [--reserved|--replaced [--history TSV_OR_JSON] [--stripped-from IMAGE]] [--pie|--pie-relr] [--text ADDR] [--data ADDR] IMAGE OBJECT...\nbald-validate [--json] --invocation DRIVER LINKER-ARG...\nbald-validate [--json] --replay-capture [--stripped-copy IMAGE] DIR SHA256 [--after DIR SHA256]...\nbald-validate [--json] --relocatable IMAGE OBJECT...";

#[derive(Default)]
pub struct Raw {
    pub relocatable: bool,
    pub driver: Option<Driver>,
    pub build_id: bald_validate_build_id::BuildId,
    pub history: Option<PathBuf>,
    pub paths: Vec<PathBuf>,
    pub text: Option<u64>,
    pub data: Option<u64>,
    pub icf: Option<Icf>,
    pub unique: Vec<String>,
    pub gc_sections: bool,
    pub stripped: bool,
    pub stripped_from: Option<PathBuf>,
    pub emit_relocs: bool,
    pub replaced: bool,
    pub reserved: bool,
    pub pie: Option<Mode>,
}

impl Raw {
    pub fn options<'a>(&self, keep_unique: &'a [&'a [u8]]) -> Options<'a> {
        Options {
            driver: self.driver,
            build_id: self.build_id,
            keep_unique,
            icf: self.icf,
            pie: self.pie,
            gc_sections: self.gc_sections,
            stripped: self.stripped,
            emit_relocs: self.emit_relocs,
            text: self.text,
            data: self.data,
            replaced: self.replaced,
            reserved: self.reserved,
            ..Options::default()
        }
    }
    pub fn parse(mut args: impl Iterator<Item = OsString>, relocatable: bool) -> Result<Option<Self>, String> {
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
                Some("--driver=gnu") if options.driver.is_none() => options.driver = Some(Driver::Gnu),
                Some("--driver=lld") if options.driver.is_none() => options.driver = Some(Driver::Lld),
                Some("--history") if history.is_none() => history = Some(PathBuf::from(args.next().ok_or(USAGE)?)),
                Some(s) if let Some(id) = s.strip_prefix("--build-id=") => options.build_id = id.parse()?,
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
                Some("--stripped-from") if options.stripped_from.is_none() => {
                    options.stripped_from = Some(PathBuf::from(args.next().ok_or(USAGE)?));
                }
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

        if paths.len() < 2 || options.stripped_from.is_some() && (!options.replaced || options.stripped) {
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

pub fn stripped_copy(
    args: &mut std::iter::Peekable<impl Iterator<Item = OsString>>,
) -> Result<Option<PathBuf>, super::Failure> {
    if args.next_if(|s| s == "--stripped-copy").is_none() {
        return Ok(None);
    }
    args.next().map(PathBuf::from).map(Some).ok_or_else(|| super::Failure::Usage("expected stripped executable".into()))
}
