//! Check that attempts, status, exact bytes and invalid UTF-8 survive
//! the ownership transfer from the host. Use only disposable scripts.
use super::exec_tests::generate;
use super::*;

const SOURCE: &str = r##"fn retry(
    path: &std::path::Path,
    mut writer: Option<std::fs::File>,
    attempts: &mut usize,
    configure: impl Fn(&mut std::process::Command),
) -> std::process::Output {
    for _ in 0..5 {
        *attempts += 1;
        let mut child = std::process::Command::new(path);
        configure(&mut child);
        match child.output() {
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                assert_eq!(error.raw_os_error(), Some(26));
                drop(writer.take());
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            output => return output.unwrap(),
        }
    }
    panic!("{} stayed busy", path.display())
}

pub fn check(path: &std::path::Path) {
    let writer = std::fs::OpenOptions::new().write(true).open(path).unwrap();
    let mut attempts = 0;
    let output = retry(path, Some(writer), &mut attempts, |child| {
        child.env_remove("A").env("LABEL", "Ω").arg("argument");
    });
    assert_eq!(attempts, 2);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 2, "{text}");
    assert_eq!(lines[0], "one");
    assert_eq!(lines[1], "two Ω argument");
    let errors = String::from_utf8(output.stderr).unwrap();
    assert_eq!(errors.lines().next(), Some("err"));
    println!("[{text}] {errors}");
}

pub fn empty() {
    let mut attempts = 0;
    let out = retry(std::path::Path::new("/bin/true"), None, &mut attempts, |_| {});
    assert_eq!(attempts, 1);
    assert!(out.status.success());
    let bytes = String::from_utf8(out.stdout).unwrap();
    assert_eq!(bytes.lines().count(), 0);
}

pub fn invalid() {
    let mut command=std::process::Command::new("/bin/sh");
    command.arg("-c").arg("printf '\\377'");
    let result=command.output().unwrap();
    let data=String::from_utf8(result.stdout).unwrap();
    println!("{data}");
}
"##;
const CLIENT: &str = r#"
fn main(){
    if let Some(path)=std::env::args().nth(1) {
        if path=="invalid" { launch::invalid(); return; }
        launch::check(std::path::Path::new(&path));
    } else {
        launch::empty();
    }
}
"#;

#[test]
fn tracks_configure_callbacks_and_borrowed_text() -> Result<()> {
    for source in [
        SOURCE.to_owned(),
        format!(
            "#[cfg(test)] mod app {{\n{SOURCE}\n}}\npub fn present()->bool{{std::process::Command::new(\"true\").status().is_ok()}}"
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let label = generate(tmp.path(), tmp.path(), &source)?;
        let package = tmp.path().join(label.trim_start_matches("//"));
        let staged = fs::read_to_string(package.join("src/lib.rs"))?;
        assert_eq!(
            staged,
            source
                .replace("std::process::", "::rt_command::")
                .replace("String::from_utf8(", "::rt_command::Text::from_utf8(")
        );
        let proof: Value = serde_json::from_slice(&fs::read(package.join(MANIFEST))?)?;
        assert_eq!(proof["fixed_width"], false);
        assert_eq!(proof["anonymous_bounds"], 1);
        let events = proof["sites"].as_array().unwrap();
        assert_eq!(events.iter().filter(|e| e["flow"] == "configure").count(), 1);
        assert_eq!(events.iter().filter(|e| e["flow"] == "receive").count(), 2);
        assert_eq!(events.iter().filter(|e| e["decode"] == "String::from_utf8").count(), 4);
        assert_eq!(events.iter().filter(|e| e["text"] == "lines").count(), 3);
        assert_eq!(events.iter().filter(|e| e["text"] == "display").count(), 4);
    }
    Ok(())
}

#[test]
fn reject_escaping_callbacks_outputs_and_text() -> Result<()> {
    for (before, after) in [
        ("fn retry(", "pub fn retry("),
        ("configure: impl Fn(", "mut configure: impl FnMut("),
        ("configure(&mut child);", "let _ = std::mem::size_of_val(&configure); configure(&mut child);"),
        ("configure(&mut child);", "let hook = &configure; hook(&mut child);"),
        ("output => return output.unwrap()", "output => return { let _ = &output; output.unwrap() }"),
        ("output => return output.unwrap()", "output => return {let mut v=output.unwrap();v.stdout.clear();v}"),
        ("child.env_remove", "let _ = std::mem::size_of_val(child); child.env_remove"),
        ("child.env_remove", "let _ = path.display(); child.env_remove"),
        ("let lines: Vec<&str>", "let _ = text.capacity(); let lines: Vec<&str>"),
        ("assert_eq!(lines.len(), 2, \"{text}\")", "assert_eq!(lines.len(), 2, \"{text:?}\")"),
        ("let text = String::", "let text: String = String::"),
        (
            "let text = String::from_utf8(output.stdout).unwrap();",
            "let text = fake(output.stdout); fn fake(bytes:Vec<u8>)->String{String::from_utf8(bytes).unwrap()}",
        ),
        ("let errors = String::", "let _ = std::mem::size_of_val(&output.stderr); let errors = String::"),
        ("let lines: Vec<&str>", "let _ = || text.lines().count(); let lines: Vec<&str>"),
        (
            "let data=String::from_utf8(result.stdout).unwrap();",
            "let data=String::from_utf8(result.stdout).unwrap_or_default();",
        ),
    ] {
        let tmp = tempfile::tempdir()?;
        let source = SOURCE.replacen(before, after, 1);
        assert_ne!(source, SOURCE);
        let err = generate(tmp.path(), tmp.path(), &source).unwrap_err();
        assert!(format!("{err:#}").contains("unsupported std::process::Command"), "{after}\n{err:#}");
    }
    Ok(())
}

#[test]
#[ignore = "builds Rust and stock Rattle clients and executes a temporary script after ETXTBSY"]
fn retries_writer_conflict_and_keeps_host_text() -> Result<()> {
    use std::os::unix::fs::PermissionsExt as _;
    let (root, _) = crate::staging::workspace()?;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let label = generate(&root, dir, SOURCE)?;
    let script = dir.join("private executable");
    fs::write(&script, "#!/bin/sh\nprintf 'one\\r\\ntwo %s %s\\n' \"$LABEL\" \"$1\"\nprintf 'err' >&2\n")?;
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700))?;
    let check = |exe: &Path| -> Result<()> {
        let ok = std::process::Command::new(exe).arg(&script).output()?;
        ensure!(
            ok.status.success() && ok.stdout == "[one\r\ntwo Ω argument\n] err\n".as_bytes() && ok.stderr.is_empty(),
            "{ok:?}"
        );
        let bad = std::process::Command::new(exe).arg("invalid").output()?;
        let diagnostic = String::from_utf8_lossy(&bad.stderr);
        ensure!(
            !bad.status.success()
                && bad.stdout.is_empty()
                && diagnostic.contains("FromUtf8Error")
                && diagnostic.contains("[255]"),
            "{bad:?}"
        );
        Ok(())
    };
    crate::compare::fixture::rust_client(dir, &dir.join("launch-src/lib.rs"), "launch", CLIENT, b"")?;
    check(&dir.join("caller"))?;
    crate::compare::fixture::linked_client(&root, &label, CLIENT, b"", "cc_deps=[],", check)?;
    Ok(())
}

#[test]
#[ignore = "checks the locked GCC command path and its separate filesystem tests"]
fn locked_wrapper_checks_exec_and_both_script_callers() -> Result<()> {
    use crate::graph;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let name = "bald-gcc-lto-route";
    let flags = ["--release", "--lib"].map(String::from);
    let roots = [String::from(name)];
    let mut graph = graph::load(repo, &roots, false, &flags)?;
    let selected = graph::closure(&graph, &roots)?;
    graph.retain(|k, _| selected.contains(k));
    let log = crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    ensure!(log["successful"] == true, "incomplete build inputs");
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("src");
    let p = &graph[name];
    crate::emit::copy(&p.src, &src)?;
    let r = Resolver::new(&graph)?;
    let id = graph::ident(name);
    r.supply_tests(&id, p)?;
    let (_, edit) = apply(dir.path(), &src, &id, p, &BTreeMap::new(), &r)?;
    let sites = edit["sites"].as_array().context("missing GCC wrapper calls")?;
    let count = |key: &str, value: &str| sites.iter().filter(|s| s[key] == value).count();
    assert_eq!(count("arguments", "Err(record)"), 1);
    assert_eq!(count("arguments", "vec(OsString)"), 1);
    assert_eq!(count("flow", "configure"), 1);
    assert_eq!(count("flow", "receive"), 2);
    assert_eq!(count("decode", "String::from_utf8"), 2);
    assert_eq!(count("text", "lines"), 4);
    // Both diagnostics in the cache test capture the decoded listing.
    assert_eq!(count("text", "display"), 2);
    assert_eq!(edit["anonymous_bounds"], 1);
    assert_eq!(edit["separate"][0]["only"], "test");
    let input = fs::read_to_string(p.src.join("lib.rs"))?;
    let output = fs::read_to_string(src.join("lib.rs"))?;
    assert_eq!(output.matches("::rt_command::Command").count(), 4);
    // The non-Unix overload is inactive in both builds.
    assert!(output.contains("exec(_command: &mut std::process::Command"));
    let restored = output
        .replace("::rt_command          ::CommandExt", "std::os::unix::process::CommandExt")
        .replace("::rt_command::Command", "std::process::Command")
        .replace("::rt_command::Output", "std::process::Output")
        .replace("::rt_command::Text::from_utf8(", "String::from_utf8(");
    ensure!(restored == input, "unexpected change to GCC wrapper");
    Ok(())
}
