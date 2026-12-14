#![forbid(unsafe_code)]
use bald_validate::{Coverage, Error, Options, validate, validate_history, validate_invocation};
use bald_validate_report::{Counts, Failure, Report, args::Raw};
use std::{ffi::OsString, process::ExitCode};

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

fn failure(error: Error) -> Failure {
    match error {
        Error::Contradiction(e) => Failure::Contradiction(e),
        Error::Unsupported(e) => Failure::Unsupported(e),
    }
}

fn finish(result: Result<Coverage, Error>) -> Result<Option<Counts>, Failure> {
    let c = result.map_err(failure)?;
    let d = c.excluded_debug;
    Ok(Some(Counts {
        sections: c.sections,
        fields: c.fields,
        bytes: c.bytes,
        frames: c.frames,
        dynamic: c.dynamic_fields,
        retained: c.retained_fields,
        folded: c.folded,
        debug: (d.sections, d.fields, d.bytes),
        symbols: None,
    }))
}

fn run(
    r: &mut Report,
    mut args: std::iter::Peekable<impl Iterator<Item = OsString>>,
) -> Result<Option<Counts>, Failure> {
    if args.next_if(|s| s == "--replay-capture").is_some() {
        r.mode = "capture";
        let (first, remaining) = bald_validate_capture::files::captures(args).map_err(Failure::Usage)?;
        r.pins = std::iter::once(&first).chain(&remaining).map(|c| c.pin().to_owned()).collect();
        r.planned = Some(r.pins.len());
        let mut current = first.load(None)?;
        let Some((last, middle)) = remaining.split_last() else {
            r.invocation(&current.invocation, &current.image);
            return finish(validate_invocation(&current.invocation, &current.image));
        };
        let mut history = bald_validate::HostedHistory::start(&current).map_err(failure)?;
        for capture in middle {
            r.stage += 1;
            current = capture.load(Some(current))?;
            history.validate(&current).map_err(failure)?;
        }
        r.stage += 1;
        let last = last.load(Some(current))?;
        r.invocation(&last.invocation, &last.image);
        return finish(history.validate(&last));
    }
    r.planned = Some(1);
    if args.next_if(|s| s == "--invocation").is_some() {
        r.mode = "invocation";
        let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
        let invocation = match bald_validate_invocation::capture(&cwd, &args.collect::<Vec<_>>()) {
            Ok(command) => command,
            Err(bald_validate_invocation::Error::Unsupported(reason)) => return Err(Failure::Unsupported(reason)),
            Err(e) => return Err(e.to_string().into()),
        };
        let image = std::fs::read(&invocation.output).map_err(|e| format!("{}: {e}", invocation.output.display()))?;
        r.invocation(&invocation, &image);
        return finish(validate_invocation(&invocation, &image));
    }
    let relocatable = args.next_if(|s| s == "--relocatable").is_some();
    if relocatable {
        r.mode = "relocatable";
    }
    let Some(raw) = Raw::parse(args, relocatable, address).map_err(Failure::Usage)? else { return Ok(None) };
    let stages = if let Some(path) = &raw.history {
        r.mode = "history";
        r.planned = None;
        bald_validate_capture::files::history(path)?
    } else {
        Vec::new()
    };
    r.planned = Some(stages.len() + 1);
    let files = bald_validate_capture::files::Stage::read(&raw.paths)?;
    let objects = files.inputs();
    r.direct(&raw, &objects, &files.image);
    if relocatable {
        let c = bald_validate_relocatable::validate(&objects, &files.image).map_err(|e| failure(e.into()))?;
        return Ok(Some(Counts {
            sections: c.sections,
            retained: c.fields,
            bytes: c.bytes,
            symbols: Some(c.symbols),
            ..Counts::default()
        }));
    }
    let keep_unique: Vec<_> = raw.unique.iter().map(String::as_bytes).collect();
    let options = Options {
        keep_unique: &keep_unique,
        icf: raw.icf,
        pie: raw.pie,
        gc_sections: raw.gc_sections,
        stripped: raw.stripped,
        emit_relocs: raw.emit_relocs,
        text: raw.text,
        data: raw.data,
        replaced: raw.replaced,
        reserved: raw.reserved,
        ..Options::default()
    };
    finish(if stages.is_empty() {
        validate(&options, &objects, &files.image)
    } else {
        let prior = stages.iter().map(|stage| (stage.image.as_slice(), stage.inputs()));
        validate_history(&options, prior, &objects, &files.image)
    })
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    let mut report = Report::new(args.next_if(|s| s == "--json").is_some());
    match run(&mut report, args).transpose() {
        None => ExitCode::SUCCESS,
        Some(result) => ExitCode::from(report.finish(result)),
    }
}
