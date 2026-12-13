#![forbid(unsafe_code)]
use bald_validate::{Coverage, Error, Options, validate, validate_history, validate_invocation};
use bald_validate_invocation::Icf;
use bald_validate_pie::Mode;
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "bald-validate [--gc-sections] [--stripped] [--emit-relocs] [--icf=safe|--icf=all [--keep-unique=NAME]...] [--reserved|--replaced [--history TSV]] [--pie|--pie-relr] [--text ADDR] [--data ADDR] IMAGE OBJECT...\nbald-validate --invocation DRIVER LINKER-ARG...\nbald-validate --replay-capture DIR SHA256\nbald-validate --relocatable IMAGE OBJECT...";

fn address(word: Option<OsString>) -> Result<u64, String> {
    let Some(s) = word.as_deref().and_then(|v| v.to_str()) else {
        return Err(USAGE.into());
    };
    match s.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => s.parse(),
    }
    .map_err(|_| format!("invalid address {s}"))
}

fn run() -> Result<u8, String> {
    let mut args = std::env::args_os().skip(1).peekable();
    if args.next_if(|s| s == "--replay-capture").is_some() {
        let dir = PathBuf::from(args.next().ok_or(USAGE)?);
        let hash = args.next().ok_or(USAGE)?;
        if args.next().is_some() {
            return Err(USAGE.into());
        }
        let replay = bald_validate_capture::replay(&dir, hash.to_str().ok_or(USAGE)?).map_err(|e| e.to_string())?;
        return Ok(report(validate_invocation(&replay.invocation, &replay.image)));
    }
    if args.next_if(|s| s == "--invocation").is_some() {
        let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
        let invocation = match bald_validate_invocation::capture(&cwd, &args.collect::<Vec<_>>()) {
            Ok(command) => command,
            Err(bald_validate_invocation::Error::Unsupported(reason)) => {
                return Ok(report(Err(Error::Unsupported(reason))));
            }
            Err(e) => return Err(e.to_string()),
        };
        let image = std::fs::read(&invocation.output).map_err(|e| format!("{}: {e}", invocation.output.display()))?;
        return Ok(report(validate_invocation(&invocation, &image)));
    }
    let relocatable = args.next_if(|s| s == "--relocatable").is_some();
    let mut options = Options::default();
    let mut unique = Vec::new();
    let mut paths = Vec::new();
    let mut history = None;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--help") => {
                println!("{USAGE}");
                return Ok(0);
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
    let keep_unique: Vec<_> = unique.iter().map(String::as_bytes).collect();
    options.keep_unique = &keep_unique;
    if paths.len() < 2 {
        return Err(USAGE.into());
    }
    let read = |paths: &[PathBuf]| {
        paths
            .iter()
            .map(|p| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display())))
            .collect::<Result<Vec<_>, _>>()
    };
    let files = read(&paths)?;
    let objects: Vec<_> = files[1..].iter().map(Vec::as_slice).collect();
    if relocatable {
        return Ok(match bald_validate_relocatable::validate(&objects, &files[0]) {
            Ok(c) => {
                println!(
                    "verified {} contributions, {} retained relocations, {} bytes, {} symbols",
                    c.sections, c.fields, c.bytes, c.symbols
                );
                0
            }
            Err(bald_validate_relocatable::Error::Unsupported(e)) => report(Err(Error::Unsupported(e))),
            Err(bald_validate_relocatable::Error::Contradiction(e)) => report(Err(Error::Contradiction(e))),
        });
    }
    let result = if let Some(path) = history {
        let rows = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let root = path.parent().ok_or(USAGE)?;
        let mut stages = Vec::new();
        for row in rows.lines() {
            if row.split('\t').any(str::is_empty) || !row.contains('\t') {
                return Err("expected IMAGE<TAB>OBJECT...".into());
            }
            stages.push(read(&row.split('\t').map(|s| root.join(s)).collect::<Vec<_>>())?);
        }
        if stages.is_empty() {
            return Err("empty history".into());
        }
        let prior = stages.iter().map(|stage| (stage[0].as_slice(), stage[1..].iter().map(Vec::as_slice).collect()));
        validate_history(&options, prior, &objects, &files[0])
    } else {
        validate(&options, &objects, &files[0])
    };
    Ok(report(result))
}

fn report(result: Result<Coverage, Error>) -> u8 {
    match result {
        Ok(c) => {
            println!(
                "verified {} contributions, {} relocation fields, {} bytes, {} unwind records, {} dynamic fields, {} retained relocations",
                c.sections, c.fields, c.bytes, c.frames, c.dynamic_fields, c.retained_fields
            );
            if c.folded != 0 {
                println!("verified {} folded contributions", c.folded);
            }
            let d = c.excluded_debug;
            if d.sections != 0 {
                println!(
                    "excluded {} non-allocated input DWARF sections, {} relocation fields, {} bytes",
                    d.sections, d.fields, d.bytes
                );
            }
            0
        }
        Err(e) => {
            eprintln!("{e}");
            match e {
                Error::Contradiction(_) => 1,
                Error::Unsupported(_) => 2,
            }
        }
    }
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or_else(|e| {
        eprintln!("{e}");
        3
    }))
}
