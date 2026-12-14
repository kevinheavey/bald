#![forbid(unsafe_code)]
use std::path::Path;

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1).peekable();
    let summary = args.next_if(|s| s == "--report").is_some();
    let args: Vec<_> = args.collect();
    let [path, pin] = &args[..] else {
        return Err("usage: bald-validate-application [--report] HISTORY.json SHA256".into());
    };
    let report =
        bald_validate_application::replay_report(Path::new(path), pin.to_str().ok_or("expected history digest")?)?;
    let out =
        if summary { serde_json::to_string_pretty(&report) } else { serde_json::to_string_pretty(&report.comparisons) };
    println!("{}", out.map_err(|err| err.to_string())?);
    Ok(())
}
