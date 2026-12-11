use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::super::{absolute, canonical_linkers, checked, digest, required_path, save};
use super::measurement::{Measurement, cpu_affinity};
use super::{Sdk, expect_stdout, positive};

const VERSION: &str = "3.50.4";
const SOURCE_DIRECTORY: &str = "sqlite-amalgamation-3500400";
const URL: &str = "https://sqlite.org/2025/sqlite-amalgamation-3500400.zip";
const SHA256: &str = "1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032";
const DRIVER: &str = include_str!("../../../../../scripts/fixtures/sqlite-query.c");

fn source(work: &Path) -> PathBuf {
    let archive = work.join("sqlite.zip");
    if !archive.exists() {
        let download = tempfile::NamedTempFile::new_in(work).unwrap();
        checked(
            Command::new("curl")
                .args(["--fail", "--silent", "--show-error", "--location", "--retry", "2", "--output"])
                .arg(download.path())
                .arg(URL),
            &work.join("sqlite-download.log"),
        );
        assert_eq!(digest(download.path()), SHA256, "SQLite source checksum mismatch");
        download.persist(&archive).unwrap();
    }
    assert_eq!(digest(&archive), SHA256, "SQLite source checksum mismatch");
    let source = work.join(SOURCE_DIRECTORY);
    if !source.exists() {
        checked(Command::new("unzip").arg("-q").arg(&archive).arg("-d").arg(work), &work.join("sqlite-extract.log"));
    }
    source
}

fn sdk_node(sdk: &Sdk) -> OsString {
    fs::read_dir(sdk.root.join("node"))
        .unwrap()
        .map(|entry| entry.unwrap().path().join("bin/node"))
        .find(|binary| binary.is_file())
        .expect("activated SDK Node binary")
        .into_os_string()
}

fn select_modes() -> Vec<String> {
    let modes = env::var("BALD_TEST_SQLITE_MODES").unwrap_or_else(|_| "native,debug,full,thin".into());
    modes
        .split(',')
        .map(|mode| {
            assert!(matches!(mode, "native" | "debug" | "full" | "thin"), "unknown SQLite build mode {mode:?}");
            mode.to_owned()
        })
        .collect()
}

fn initialize_report(linker: &Path, report: &Path) {
    let manifest = linker.parent().unwrap().parent().unwrap().join("package.json");
    let package: Value = serde_json::from_slice(&fs::read(manifest).unwrap()).unwrap();
    fs::create_dir_all(report.parent().unwrap()).unwrap();
    save(
        report,
        &json!({
            "application": format!("SQLite {VERSION}"),
            "source_sha256": SHA256,
            "package_llvm_version": package["llvm_version"],
            "cpu_affinity": cpu_affinity().expect("SQLite instruction measurement requires Linux CPU affinity"),
            "runs": [],
        }),
    );
}

#[test]
#[ignore = "requires an activated Emscripten SDK, a packaged Bald linker, and the pinned SQLite source"]
fn sqlite_application() {
    let work = required_path("BALD_TEST_SQLITE_DIRECTORY");
    fs::create_dir_all(&work).unwrap();
    let work = work.canonicalize().unwrap();
    let linkers = canonical_linkers();
    assert_eq!(linkers.len(), 1, "SQLite acceptance requires one Bald linker");
    let linker = &linkers[0];
    let samples = positive("BALD_TEST_SQLITE_SAMPLES").unwrap_or(5);
    let report = env::var_os("BALD_TEST_SQLITE_INSTRUCTIONS").map(absolute);
    let modes = select_modes();
    let sdk = Sdk::from_environment();
    let node = sdk_node(&sdk);
    let source = source(&work);
    let query = work.join("query.c");
    fs::write(&query, DRIVER).unwrap();
    if let Some(report) = &report {
        initialize_report(linker, report);
    }
    let mut records = Vec::new();
    for mode in modes {
        let lto = matches!(mode.as_str(), "full" | "thin").then_some(mode.as_str());
        let tools = work.join(format!("tools-{mode}"));
        for tool in fs::read_dir(&sdk.llvm).unwrap().map(Result::unwrap) {
            let path = tools.join(tool.file_name());
            if let Ok(metadata) = path.symlink_metadata()
                && (metadata.is_file() || metadata.file_type().is_symlink())
            {
                fs::remove_file(path).unwrap();
            }
        }
        let measurement = report.as_ref().map(|report| {
            let mut data: Value = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
            data["lto"] = json!(lto);
            save(report, &data);
            Measurement::new(&sdk, &work, linker, report, samples)
        });
        sdk.overlay(&tools, measurement.as_ref().map_or(linker, |m| &m.shim));
        let output = work.join(format!("{mode}.js"));
        let mut include = OsString::from("-I");
        include.push(&source);
        let mut flags: Vec<OsString> = [
            "-O2".into(),
            "-DSQLITE_THREADSAFE=0".into(),
            "-DSQLITE_OMIT_LOAD_EXTENSION".into(),
            include,
            "-sENVIRONMENT=node".into(),
            "-sEXIT_RUNTIME=1".into(),
            "-Wl,--stack-first".into(),
        ]
        .into();
        if mode == "debug" {
            flags.push("-g".into());
        }
        if let Some(lto) = lto {
            flags.push(format!("-flto={lto}").into());
            flags.push("-Wl,--thinlto-jobs=2".into());
        }
        flags.push("-Wl,--threads=2".into());
        let compile = |tools: &Path| {
            let mut command = sdk.compile(&work, tools, None, "emcc");
            command.arg(source.join("sqlite3.c")).arg(&query).args(&flags).arg("-o").arg(&output);
            command
        };
        let mut candidate = compile(&tools);
        candidate.env("BALD_EMCC_CASE", format!("sqlite-{mode}"));
        if let Some(measurement) = &measurement {
            measurement.environment(&mut candidate);
        }
        checked(&mut candidate, &work.join(format!("{mode}-bald.log")));
        let actual = sdk.run_node(&work, &node, [&output]);
        expect_stdout(&actual, "sqlite=ok");
        checked(&mut compile(&sdk.llvm), &work.join(format!("{mode}-sdk.log")));
        let expected = sdk.run_node(&work, &node, [&output]);
        assert!(expected.status.success(), "SDK SQLite {mode}: {}", String::from_utf8_lossy(&expected.stderr));
        assert_eq!(actual.stdout, expected.stdout, "SQLite {mode} output");
        records.push(json!({"mode": mode, "result": "sqlite=ok", "source_sha256": SHA256}));
        save(&work.join("acceptance.json"), &json!(records));
        println!("PASS: SQLite {VERSION} {mode} Bald and SDK");
    }
}
