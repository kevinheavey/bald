use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use super::{evaluate, successful};

mod elf;
mod elf_inputs;
mod macho;
mod pe;

fn compile(root: &Path, target: &str, input: &str, output: &str, source: &str, optimize: bool) {
    fs::write(root.join(input), source).unwrap();
    let mut command = Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
    command.current_dir(root).arg(format!("--target={target}"));
    if optimize {
        command.arg("-O1");
    }
    successful(command.args(["-c", input, "-o", output]));
}

fn check(format: &str, paths: &[&Path]) -> Value {
    evaluate(
        r#"
from importlib import import_module
checker = import_module(data["format"])
result = [checker.check(path) for path in data["paths"]]
"#,
        json!({"format": format, "paths": paths}),
    )
}

fn rules(format: &str, root: &Path, bytes: &[u8]) -> BTreeSet<String> {
    let file = root.join("verifier-fixture");
    fs::write(&file, bytes).unwrap();
    let report = check(format, &[&file]);
    report[0]
        .as_array()
        .expect("the fixture must still be recognized")
        .iter()
        .map(|problem| problem[0].as_str().unwrap().to_owned())
        .collect()
}

fn clean(format: &str, paths: &[&Path]) {
    let report = check(format, paths);
    let rows = report.as_array().unwrap();
    assert_eq!(rows.len(), paths.len());
    for (path, row) in paths.iter().zip(rows) {
        assert_eq!(*row, json!([]), "{}", path.display());
    }
}
