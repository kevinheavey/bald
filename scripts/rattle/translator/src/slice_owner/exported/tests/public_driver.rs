//! A separate check of the public projection with no foreign edges.
//! These results never substitute for the release bstr results.
use super::*;
use std::process::Command;

fn provider(root: &Path) -> Result<Package> {
    let mutation = "impl AsMut<[u8]> for Packet {fn as_mut(&mut self)->&mut [u8]{&mut self.data}}";
    package(root, API, &format!("{BUFFER}{INPUT}{mutation}"), COMPARE)
}

fn driver() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_packets.rs")
}

fn compile(cmd: &mut Command) -> Result<()> {
    let out = cmd.output()?;
    ensure!(out.status.success(), "failed {cmd:?}: {}", String::from_utf8_lossy(&out.stderr));
    Ok(())
}

#[test]
fn public_rust_packets() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let p = provider(root)?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (label, _) = crate::emit::generate(root, "wire", &p, &BTreeMap::new(), &r)?;
    let stage = Package { src: root.join(label.trim_start_matches("//")).join("src"), ..p.clone() };
    let src = root.join("src");
    fs::create_dir(&src)?;
    let client = src.join("main.rs");
    fs::copy(driver(), &client)?;
    let mut original = None;
    for (directory, library) in [("original", &p), ("projected", &stage)] {
        let dir = root.join(directory);
        fs::create_dir(&dir)?;
        let search = format!("dependency={}", dir.display());
        let imports = [format!("wire={}", dir.join("libwire.rlib").display())];
        compile(&mut crate::compare::reference_library(&dir, &search, "wire", library, &r)?)?;
        let binary = dir.join("packets");
        compile(
            Command::new("rustc")
                .args(["--target", graph::TARGET, "--edition=2024", "-O", "-L", &search, "--extern", &imports[0]])
                .arg(&client)
                .arg("-o")
                .arg(&binary),
        )?;
        let out = Command::new(&binary).output()?;
        ensure!(out.status.success() && out.stdout == b"1536 3840\n" && out.stderr.is_empty(), "{out:?}");
        ensure!(out == Command::new(&binary).output()?, "unstable packet fixture");
        if let Some(before) = &original {
            assert_eq!(before, &out);
        } else {
            let notes = overlay::driver(root, &[("wire", &label)], &imports, &search, &src, &r)?.context("no views")?;
            ensure!(notes["files"][0]["file"] == "main.rs", "missing packet projection");
            original = Some(out);
        }
    }
    Ok(())
}

#[test]
#[ignore = "uses stock Rattle and requires a strict executable verdict"]
fn public_packet_verdict() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = provider(tmp.path())?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = crate::emit::generate(&root, "wire", &p, &BTreeMap::new(), &r)?;
    crate::compare::run_units(&root, &[("wire".into(), &p, &label)], &driver(), Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing packet driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["byte_strings"]["files"][0]["file"] == "main.rs"
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict packet verdict"
    );
    eprintln!("public packet verdict: {client}");
    Ok(())
}
