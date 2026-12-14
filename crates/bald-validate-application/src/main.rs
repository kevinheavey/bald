#![forbid(unsafe_code)]
use std::path::Path;

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [path, pin] = &args[..] else {
        return Err("usage: bald-validate-application HISTORY.json SHA256".into());
    };
    let rows = bald_validate_application::replay(Path::new(path), pin.to_str().ok_or("expected history digest")?)?;
    println!("{}", serde_json::to_string_pretty(&rows).map_err(|err| err.to_string())?);
    Ok(())
}
