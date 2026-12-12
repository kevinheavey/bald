//! Paths with spaces, quotes, backslashes, Unicode and, on Unix, bytes that
//! are not UTF-8, through both transports.

use std::ffi::OsString;
use std::path::Path;

use bald_test_support_cli_audit_runner::{Args, FRONTENDS, Task, joined, read_bytes, remove, write};

fn examples() -> Vec<(&'static str, OsString, OsString)> {
    let examples: Vec<(&str, OsString, OsString)> = vec![
        ("spaces", "input dir/input name.o".into(), "output with spaces".into()),
        ("unicode", "日本語 München/δοκιμή.o".into(), "wynik ćma".into()),
        ("punctuation", "O'Brian & family/input #1.o".into(), "result #1".into()),
        ("leading-at", "./@input.o".into(), "output".into()),
    ];
    // Unix paths may be any bytes; Windows ones must be valid UTF-16.
    #[cfg(unix)]
    let examples = {
        use std::os::unix::ffi::OsStringExt;
        let mut examples = examples;
        let native = |bytes: &[u8]| OsString::from_vec(bytes.to_vec());
        examples.extend([
            ("backslashes", r"input dir\name.o".into(), r"output dir\name".into()),
            ("double-quotes", "input \"quote\".o".into(), "output \"quote\"".into()),
            ("native-input", native(b"input-\xff.o"), "output".into()),
            ("native-output", "input.o".into(), native(b"output-\xff.bin")),
            ("joined-native-output", "input.o".into(), native(b"output-\xff.bin")),
        ]);
        examples
    };
    examples
}

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let original = read_bytes(obj).ok_or("the fixture object is missing")?;
    for (label, src, dest) in examples() {
        let cwd = root.join(format!("path-{label}"));
        let input = cwd.join(&src);
        if let Some(parent) = input.parent() {
            std::fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
        }
        write(&input, &original);
        let output = cwd.join(&dest);
        let joined_output = label == "joined-native-output";
        let output_args: Vec<OsString> = if driver.name == "coff" {
            vec![joined(if joined_output { "/OUT:" } else { "/out:" }, &dest)]
        } else if joined_output {
            vec![joined("--output=", &dest)]
        } else {
            vec!["-o".into(), dest.clone()]
        };
        let flags = Args::default().args(&driver.flags).args(output_args).arg(&src);
        let reference = task.invoke(task.reference().args(&flags.0), &cwd, false);
        if reference.failed() || read_bytes(&output).is_none() {
            // Some reference drivers only accept separated output spelling.
            task.health(&format!("{label}/reference"), &reference);
            if !joined_output {
                task.check(false, "reference-path-links", label, &reference, "");
            }
            continue;
        }
        let mut baseline = None;
        for (frontend, response) in FRONTENDS {
            remove(&output);
            let result = task.invoke(task.bald(frontend, false).args(&flags.0), &cwd, response);
            let case = format!("{label}/{frontend}/{}", if response { "response" } else { "argv" });
            let image = read_bytes(&output);
            task.health(&case, &result);
            task.check(result.ok() && image.is_some(), "path-links", &case, &result, "");
            task.check(
                read_bytes(&input).as_deref() == Some(&original[..]),
                "path-preserves-input",
                &case,
                &result,
                "",
            );
            if let Some(image) = image {
                let first = baseline.get_or_insert_with(|| image.clone());
                let same = *first == image;
                task.check(same, "path-output-bytes", &case, &result, "");
            }
        }
    }
    Ok(())
}
