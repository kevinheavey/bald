#![forbid(unsafe_code)]
use bald_validate::{Coverage, Error, RawHistory, validate, validate_invocation};
use bald_validate_report::{Failure, Report, args::Raw};
use std::{ffi::OsString, process::ExitCode};

fn failure(error: Error) -> Failure {
    match error {
        Error::Contradiction(e) => Failure::Contradiction(e),
        Error::Unsupported(e) => Failure::Unsupported(e),
    }
}

fn run(
    r: &mut Report,
    mut args: std::iter::Peekable<impl Iterator<Item = OsString>>,
) -> Result<Option<Coverage>, Failure> {
    if args.next_if(|s| s == "--replay-capture").is_some() {
        r.mode = "capture";
        let package = bald_validate_report::args::stripped_copy(&mut args)?;
        let (first, remaining) = bald_validate_capture::files::captures(args).map_err(Failure::Usage)?;
        r.pins = std::iter::once(&first).chain(&remaining).map(|c| c.pin().to_owned()).collect();
        r.planned = Some(r.pins.len());
        let mut current = first.load(None)?;
        r.invocation(&current.invocation, &current.image);
        let mut c = if remaining.is_empty() {
            validate_invocation(&current.invocation, &current.image).map_err(failure)?
        } else {
            let (mut history, mut c) = bald_validate::CaptureHistory::start_with_coverage(&current).map_err(failure)?;
            for capture in remaining {
                r.advance(c)?;
                current = capture.load(Some(current))?;
                r.invocation(&current.invocation, &current.image);
                c = history.validate(&current).map_err(failure)?;
            }
            c
        };
        if let Some(path) = package {
            if !bald_validate_evidence::static_link::StaticProfile::eligible(&current.invocation)
                || current.invocation.stripped
            {
                return Err(Failure::Unsupported("expected a named static incremental capture".into()));
            }
            let bytes = std::fs::read(&path).map_err(|why| format!("cannot read {}: {why}", path.display()))?;
            r.stripped_copy(bald_validate_capture::digest(&bytes));
            bald_validate_mapping::stripped_pair(&current.image, &bytes).map_err(|e| failure(e.into()))?;
            c.checks.stripped_copy = true;
        }
        return Ok(Some(c));
    }
    r.planned = Some(1);
    if args.next_if(|s| s == "--invocation").is_some() {
        r.mode = "invocation";
        let (invocation, image) = bald_validate_report::args::invocation(&args.collect::<Vec<_>>())?;
        r.invocation(&invocation, &image);
        return validate_invocation(&invocation, &image).map(Some).map_err(failure);
    }
    let relocatable = args.next_if(|s| s == "--relocatable").is_some();
    if relocatable {
        r.mode = "relocatable";
    }
    let Some(raw) = Raw::parse(args, relocatable).map_err(Failure::Usage)? else { return Ok(None) };
    let stages = if let Some(path) = &raw.history {
        r.mode = "history";
        r.planned = None;
        bald_validate_capture::files::history(path)?
    } else {
        Vec::new()
    };
    r.planned = Some(stages.len() + 1);
    if relocatable {
        let files = bald_validate_capture::files::Stage::read(&raw.paths)?;
        let objects = files.inputs();
        r.direct(&raw, &objects, &files.image);
        let c = bald_validate_relocatable::validate(&objects, &files.image).map_err(|e| failure(e.into()))?;
        return Ok(Some(c.into()));
    }
    let keep_unique: Vec<_> = raw.unique.iter().map(String::as_bytes).collect();
    let options = raw.options(&keep_unique);
    let mut prior = RawHistory::new(options);
    for paths in stages {
        let files = bald_validate_capture::files::Stage::read(&paths)?;
        let inputs: Vec<_> = files.objects.iter().map(Vec::as_slice).collect();
        r.direct(&raw, &inputs, &files.image);
        let c = prior.validate(&inputs, files.image).map_err(failure)?;
        r.advance(c)?;
    }
    let files = bald_validate_capture::files::Stage::read(&raw.paths)?;
    let inputs: Vec<_> = files.objects.iter().map(Vec::as_slice).collect();
    r.direct(&raw, &inputs, &files.image);
    let c = if let Some(path) = &raw.stripped_from {
        let named =
            std::fs::read(path).map_err(|why| format!("cannot read placement witness {}: {why}", path.display()))?;
        prior.validate_stripped(&inputs, named, &files.image)
    } else if raw.history.is_some() {
        prior.validate(&inputs, files.image)
    } else {
        validate(&options, &inputs, &files.image)
    };
    c.map(Some).map_err(failure)
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    let mut report = Report::new(args.next_if(|s| s == "--json").is_some());
    match run(&mut report, args).transpose() {
        None => ExitCode::SUCCESS,
        Some(result) => ExitCode::from(report.finish(result)),
    }
}
