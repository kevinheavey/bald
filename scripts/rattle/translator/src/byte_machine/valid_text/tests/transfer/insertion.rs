use super::*;
use crate::reports::digest;
use std::{os::unix::process::ExitStatusExt, process::Command};

fn failures(exe: &Path) -> Result<()> {
    for (index, message) in [
        "expected 1 to be <= 0\n",
        "expected 4 to be <= 3\n",
        "expected 18446744073709551615 to be <= 3\n",
        "rejected before bounds check\n",
    ]
    .into_iter()
    .enumerate()
    {
        let run = || -> Result<_> {
            let cwd = tempfile::tempdir()?;
            let out = Command::new(exe).arg(index.to_string()).current_dir(cwd.path()).output()?;
            ensure!(fs::read_dir(cwd.path())?.next().is_none(), "unexpected insertion file");
            Ok(out)
        };
        let out = run()?;
        ensure!(out == run()? && out.stdout.is_empty(), "unstable insertion failure {index}");
        ensure!(matches!(out.status.signal(), Some(4 | 6)), "unexpected insertion status {out:?}");
        let error = std::str::from_utf8(&out.stderr)?;
        let payload = error.strip_prefix("panicked: ").or_else(|| {
            let (_, payload) = error.strip_prefix("panicked at ")?.split_once(":\n")?;
            Some(payload)
        });
        ensure!(payload == Some(message), "insertion panic {index}: {error}");
    }
    Ok(())
}

#[test]
#[ignore = "verify overlapping movement, copy, length and the caller against the selected Rust method"]
fn strict_insertions() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = Graph::new();
    let resolver = Resolver::new(&g)?;
    let (p, label) = isolate(&root, tmp.path(), &resolver, true, true)?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_insertions.rs");
    let driver = tmp.path().join("insert.rs");
    fs::write(&driver, fs::read_to_string(source)?.replace("use bstr::ByteVec;", "use octets::ByteVec;"))?;
    eprintln!("strict insertion library {label}");
    crate::compare::run_units(
        &root,
        &[("octets".into(), &p, &label)],
        &driver,
        Default::default(),
        tmp.path(),
        &resolver,
    )?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing insertion driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    let first = &report["runs"]["rattle"][0]["stdout"];
    ensure!(
        report["matched"] == true
            && first["newlines"] == 8312
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == digest(&exe.with_extension("verdict"))?,
        "missing insertion verdict {report}"
    );
    eprintln!("insertion driver {client} {first}");
    failures(&exe.with_extension("verdict"))?;

    let file = "src/ext_vec/rattle_byte_gap.rt";
    for (from, to) in [
        ("__bald_gap_base + at)", "__bald_gap_base + 0)"),
        ("__bald_gap_tail, len - at", "__bald_gap_tail, len - len"),
        ("__bald_gap_ptr, len + __bald_gap_count", "__bald_gap_ptr, len + 0"),
    ] {
        let log = byte_machine::tests::reject_edit(&root, &label, file, from, to)?;
        ensure!(
            log.contains("proofs/ByteGap.antt:") && log.contains("error:"),
            "inconclusive insertion control {to}: {log}"
        );
    }
    Ok(())
}
