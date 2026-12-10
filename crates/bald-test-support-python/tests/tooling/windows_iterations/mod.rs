use std::fs::{self, File, FileTimes};
use std::path::Path;
use std::process::Command;

use serde_json::Value;

use super::{evaluate, successful};

mod apps;
mod chromium;

fn iteration(script: &str, body: &str, data: Value) -> Value {
    evaluate(
        &format!(
            r#"
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch
with redirect_stdout(sys.stderr):
    iteration = load_script({script:?})
    root = Path(data["root"])
{body}
"#
        ),
        data,
    )
}

fn git(root: &Path, args: &[&str]) {
    successful(Command::new("git").arg("-C").arg(root).args(args));
}

fn rewrite_preserving_mtime(path: &Path, contents: &str) {
    let metadata = fs::metadata(path).unwrap();
    fs::write(path, contents).unwrap();
    File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(
            FileTimes::new().set_accessed(metadata.accessed().unwrap()).set_modified(metadata.modified().unwrap()),
        )
        .unwrap();
}

fn write_json(path: &Path, value: &Value) {
    fs::write(path, value.to_string()).unwrap();
}

fn assert_error(value: &Value, kind: &str, message: &str) {
    assert_eq!(value[0], kind, "{value}");
    assert!(value[1].as_str().unwrap().contains(message), "{value}");
}
