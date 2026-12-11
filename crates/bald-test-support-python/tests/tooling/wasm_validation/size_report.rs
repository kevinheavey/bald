use std::fs;
use std::path::PathBuf;
use std::process::Output;

use serde_json::{Value, json};

use super::super::{run, workspace};

const MODULE: &[u8] = b"\0asm\x01\0\0\0";
const SHA: &str = "93a44bbb96c751218e4c00d479e4c14358122a389acca16205b1e4d0dc5f9476";

struct Fixture {
    directory: tempfile::TempDir,
    manifest: Value,
}

impl Fixture {
    fn new() -> Self {
        let directory = tempfile::tempdir().unwrap();
        fs::create_dir(directory.path().join("case")).unwrap();
        let runs: Vec<_> = ["lld", "bald"].into_iter().map(|linker| {
            fs::write(directory.path().join("case").join(format!("{linker}-direct.wasm")), MODULE).unwrap();
            json!({"case": "case", "linker": linker, "partial": false, "wasm_bytes": MODULE.len(), "wasm_sha256": SHA})
        }).collect();
        Self {
            directory,
            manifest: json!({"status": "passed", "expected_runs": 2, "linkers": {}, "sources": {}, "runs": runs}),
        }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.directory.path().join(name)
    }

    fn report(&self) -> Output {
        let manifest = self.path("acceptance.json");
        fs::write(&manifest, serde_json::to_vec(&self.manifest).unwrap()).unwrap();
        run(bald_test_support_python::uv()
            .args(["run", "--managed-python", "--script"])
            .arg(workspace().join("scripts/report-wasm-sizes.py"))
            .arg(manifest)
            .arg("--output")
            .arg(self.path("report.json")))
    }

    fn rejected(&self, message: &str) {
        let result = self.report();
        assert!(!result.status.success(), "{result:?}");
        assert!(String::from_utf8_lossy(&result.stderr).contains(message), "{result:?}");
        assert!(!self.path("report.json").exists());
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn size_report_is_deterministic_and_preserves_the_module() {
    let fixture = Fixture::new();
    let first = fixture.report();
    assert!(first.status.success(), "{first:?}");
    let first = fs::read(fixture.path("report.json")).unwrap();
    let second = fixture.report();
    assert!(second.status.success(), "{second:?}");
    assert_eq!(fs::read(fixture.path("report.json")).unwrap(), first);
    let value: Value = serde_json::from_slice(&first).unwrap();
    assert_eq!(value["runs"][1]["delta_vs_lld"], json!({"raw": 0, "gzip": 0, "brotli": 0}));
    assert_eq!(fs::read(fixture.path("case/bald-direct.wasm")).unwrap(), MODULE);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn size_report_requires_complete_unique_unchanged_outputs_and_a_reference() {
    let mut fixture = Fixture::new();
    let output = fixture.path("case/bald-direct.wasm");
    fs::write(&output, [MODULE, b"changed"].concat()).unwrap();
    fixture.rejected("changed since acceptance");
    fs::write(&output, MODULE).unwrap();
    fixture.manifest["status"] = json!("running");
    fixture.rejected("complete and passed");
    fixture.manifest["status"] = json!("passed");
    fixture.manifest["expected_runs"] = json!(3);
    fixture.rejected("complete and passed");
    fixture.manifest["expected_runs"] = json!(2);
    fixture.manifest["runs"][1] = fixture.manifest["runs"][0].clone();
    fixture.rejected("duplicate");
    fixture.manifest["runs"].as_array_mut().unwrap().truncate(1);
    fixture.manifest["runs"][0]["linker"] = json!("bald");
    fixture.manifest["expected_runs"] = json!(1);
    fixture.rejected("missing LLD");
}
