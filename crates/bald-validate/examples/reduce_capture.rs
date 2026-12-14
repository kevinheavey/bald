//! reduce_capture NEW_DIR --replay-capture DIR SHA256 [--after DIR SHA256]...
//! For small failures only. Recheck every surviving predecessor on every trial.
#![forbid(unsafe_code)]
use bald_validate::{CaptureHistory, Error, validate_invocation};
use bald_validate_capture::{files::captures, reduction::Frozen};
use serde_json::json;
use std::{fs, path::PathBuf};

fn failure(stages: &[Frozen]) -> Option<(usize, Error)> {
    let first = &stages.first()?.replay;
    if stages.len() == 1 {
        return validate_invocation(&first.invocation, &first.image).err().map(|e| (0, e));
    }
    let mut history = match CaptureHistory::start(first) {
        Ok(history) => history,
        Err(e) => return Some((0, e)),
    };
    stages.iter().enumerate().skip(1).find_map(|(i, s)| history.validate(&s.replay).err().map(|e| (i, e)))
}

fn reproduces(stages: &[Frozen], reason: &Error) -> bool {
    failure(stages).is_some_and(|(i, e)| i + 1 == stages.len() && &e == reason)
}

fn minimize(stages: &mut Vec<Frozen>, reason: &Error) -> Vec<usize> {
    let mut sources: Vec<_> = (1..=stages.len()).collect();
    loop {
        let mut reduced = false;
        for i in (0..stages.len() - 1).rev() {
            let stage = stages.remove(i);
            if reproduces(stages, reason) {
                sources.remove(i);
                reduced = true;
            } else {
                stages.insert(i, stage);
            }
        }
        for i in 0..stages.len() {
            let mut width = stages[i].replay.invocation.expanded.len().div_ceil(2);
            while width > 0 {
                let mut at = 0;
                while at + width <= stages[i].replay.invocation.expanded.len() {
                    let mut words = stages[i].replay.invocation.expanded.clone();
                    words.drain(at..at + width);
                    if let Ok(trial) = stages[i].trial(&words) {
                        let old = std::mem::replace(&mut stages[i], trial);
                        if reproduces(stages, reason) {
                            reduced = true;
                            continue;
                        }
                        stages[i] = old;
                    }
                    at += if width > 2 { width / 2 } else { 1 };
                }
                width = if width == 1 { 0 } else { width.div_ceil(2) };
            }
        }
        if !reduced {
            return sources;
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let out = std::path::absolute(PathBuf::from(args.next().ok_or("expected destination")?))?;
    if args.next().as_deref() != Some("--replay-capture".as_ref()) {
        return Err("expected --replay-capture".into());
    }
    let (first, rest) = captures(args)?;
    let mut stages = std::iter::once(&first).chain(&rest).map(Frozen::load).collect::<Result<Vec<_>, _>>()?;
    let Some((index, reason @ Error::Contradiction(_))) = failure(&stages) else {
        return Err("expected an output contradiction".into());
    };
    stages.truncate(index + 1);
    if !reproduces(&stages, &reason) {
        return Err("failure requires initial history context".into());
    }
    let sources = minimize(&mut stages, &reason);
    let pins: Vec<_> = std::iter::once(&first).chain(&rest).map(|s| s.pin()).collect();
    fs::create_dir(&out)?;
    let mut argv = vec![];
    let mut relative = vec![];
    for i in std::iter::once(stages.len() - 1).chain(0..stages.len() - 1) {
        let path = out.join(i.to_string());
        let pin = stages[i].write(&path)?;
        let flag = if argv.is_empty() { "--replay-capture" } else { "--after" };
        relative.extend([flag.to_owned(), i.to_string(), pin.clone()]);
        argv.extend([flag.to_owned(), path.to_str().ok_or("expected UTF-8 destination")?.to_owned(), pin]);
    }
    let (start, edits) = captures(argv.iter().skip(1).map(Into::into))?;
    let saved = std::iter::once(&start).chain(&edits).map(Frozen::load).collect::<Result<Vec<_>, _>>()?;
    if !reproduces(&saved, &reason) {
        return Err("saved case changed failure".into());
    }
    let report = json!({
        "synthetic":true,"original_failed_capture":index+1,"first_failure":reason.to_string(),
        "original_pins":pins,"retained_stages":sources,"validator_args":argv,"relative_validator_args":relative
    });
    fs::write(out.join("regression.json"), serde_json::to_vec_pretty(&report)?)?;
    println!("{report}");
    Ok(())
}
