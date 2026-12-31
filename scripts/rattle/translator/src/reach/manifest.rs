//! Fresh target directories must produce the same Cargo inputs.
//! Give every private build the standard reproducible build timestamp.
//! Retain byte equality for everything the tools actually generated.
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;
use std::{env, ffi::OsString, fs, path::Path, process::Command};

fn epoch(value: Option<OsString>) -> Result<String> {
    let Some(value) = value else { return Ok("0".to_owned()) };
    let value = value.into_string().map_err(|_| anyhow::anyhow!("expected an integer SOURCE_DATE_EPOCH"))?;
    ensure!(
        value.bytes().all(|b| b.is_ascii_digit()) && value.parse::<u64>().is_ok_and(|n| n <= 253_402_300_799),
        "invalid SOURCE_DATE_EPOCH for native code generation"
    );
    Ok(value)
}

pub(super) fn configure(cmd: &mut Command) -> Result<String> {
    let epoch = epoch(env::var_os("SOURCE_DATE_EPOCH"))?;
    cmd.env("SOURCE_DATE_EPOCH", &epoch);
    Ok(epoch)
}

// Diagnostics identify the unit and field without printing environment
// values. Parsing a difference can never turn it into a match.
fn changed(a: &Value, b: &Value, prefix: &str) -> String {
    if let (Some(left), Some(right)) = (a.as_object(), b.as_object()) {
        for key in left.keys().chain(right.keys()) {
            if left.get(key) != right.get(key) {
                let name = if prefix.is_empty() { key.clone() } else { format!("{prefix}.{key}") };
                return match (left.get(key), right.get(key)) {
                    (Some(x), Some(y)) => changed(x, y, &name),
                    _ => name,
                };
            }
        }
    }
    prefix.to_owned()
}
pub(super) fn require_equal(before: &Path, after: &Path) -> Result<()> {
    let read = |dir: &Path| fs::read(dir.join("units.json"));
    let a = read(before)?;
    let b = read(after)?;
    if a == b {
        return Ok(());
    }
    let left: Value = serde_json::from_slice(&a).context("invalid original Cargo manifest")?;
    let right: Value = serde_json::from_slice(&b).context("invalid recheck Cargo manifest")?;
    let field = changed(&left, &right, "");
    if field.is_empty() {
        bail!("Cargo target configuration changed in serialized manifest")
    }
    bail!("Cargo target configuration changed at {field}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn reproducible_clock_is_scoped_to_private_builds() -> Result<()> {
        assert_eq!(epoch(None)?, "0");
        for value in ["0", "1700000000", "0000030", "253402300799"] {
            assert_eq!(epoch(Some(value.into()))?, value);
        }
        for value in ["", "-1", "0.5", "1\n", "253402300800", "18446744073709551616", "+1"] {
            assert!(epoch(Some(value.into())).is_err());
        }
        let inherited = env::var_os("SOURCE_DATE_EPOCH");
        let mut cmd = Command::new("printenv");
        let value = configure(&mut cmd)?;
        let result = cmd.arg("SOURCE_DATE_EPOCH").output()?;
        assert!(result.status.success());
        assert_eq!(result.stdout, format!("{value}\n").as_bytes());
        assert_eq!(inherited, env::var_os("SOURCE_DATE_EPOCH"));
        Ok(())
    }

    #[test]
    fn timestamp_does_not_exempt_any_build_output() -> Result<()> {
        let a = tempfile::tempdir()?;
        let b = tempfile::tempdir()?;
        let before = a.path().join("units.json");
        let after = b.path().join("units.json");
        let original = json!({"source_date_epoch":"0",
            "units":{"support":{"build_inputs":{"build_script":{"out_dir_sha256":"original bytes"}}}}});
        let bytes = serde_json::to_vec(&original)?;
        fs::write(before, &bytes)?;
        fs::write(&after, &bytes)?;
        require_equal(a.path(), b.path())?;
        let mut edited = original.clone();
        edited["units"]["support"]["build_inputs"]["build_script"]["out_dir_sha256"] = json!("changed bytes");
        fs::write(&after, serde_json::to_vec(&edited)?)?;
        let err = require_equal(a.path(), b.path()).unwrap_err().to_string();
        assert!(err.ends_with("units.support.build_inputs.build_script.out_dir_sha256"), "{err}");
        assert!(!err.contains("bytes"));
        for value in [json!({}), json!({"units":original["units"],"source_date_epoch":"1"}), original] {
            fs::write(&after, serde_json::to_vec_pretty(&value)?)?;
            assert!(require_equal(a.path(), b.path()).is_err());
        }
        Ok(())
    }
}
