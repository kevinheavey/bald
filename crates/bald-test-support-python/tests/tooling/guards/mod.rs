use std::fs;
use std::path::Path;
use std::process::Output;

use super::{python, run};

mod duplicates;
mod env_reads;
mod include_macros;
mod path_attributes;
mod publish_deps;
mod skips;

fn write_tree(root: &Path, files: &[(&str, &str)]) {
    for (name, contents) in files {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }
}

fn scan_tree(script: &str, root: &Path) -> Output {
    run(python()
        .args([
            "-c",
            r#"import sys
from pathlib import Path
from script_support import load_script
sys.exit(load_script(sys.argv[1]).main(Path(sys.argv[2])))"#,
            script,
        ])
        .arg(root))
}
