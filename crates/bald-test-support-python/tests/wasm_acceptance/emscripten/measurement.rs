use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

use super::super::{checked, digest, save, workspace};
use super::Sdk;

pub(super) fn positive(name: &str) -> Option<u32> {
    std::env::var_os(name).map(|value| {
        value
            .to_str()
            .and_then(|value| value.parse::<u32>().ok())
            .filter(|n| *n > 0)
            .unwrap_or_else(|| panic!("{name} must be a positive integer"))
    })
}

pub(super) struct Measurement<'a> {
    sdk: &'a Sdk,
    work: &'a Path,
    linker: &'a Path,
    pub(super) report: &'a Path,
    pub(super) shim: PathBuf,
    samples: u32,
}

impl<'a> Measurement<'a> {
    pub(super) fn new(sdk: &'a Sdk, work: &'a Path, linker: &'a Path, report: &'a Path, samples: u32) -> Self {
        fs::create_dir_all(report.parent().unwrap()).unwrap();
        let shim = work.join("measure-linker");
        fs::write(
            &shim,
            r#"#!/bin/sh
exec "$BALD_EMSCRIPTEN_MEASURE_DRIVER" --bald "$BALD_EMSCRIPTEN_MEASURE_BALD" \
    --lld "$BALD_EMSCRIPTEN_MEASURE_LLD" --report "$BALD_EMSCRIPTEN_MEASURE_REPORT" \
    --samples "$BALD_EMSCRIPTEN_MEASURE_SAMPLES" -- "$@"
"#,
        )
        .unwrap();
        fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
        Self { sdk, work, linker, report, shim, samples }
    }

    pub(super) fn environment(&self, command: &mut Command) {
        command
            .env("BALD_EMSCRIPTEN_MEASURE_DRIVER", workspace().join("scripts/wasm-emscripten-measure.py"))
            .env("BALD_EMSCRIPTEN_MEASURE_BALD", self.linker)
            .env("BALD_EMSCRIPTEN_MEASURE_LLD", self.sdk.llvm.join("wasm-ld"))
            .env("BALD_EMSCRIPTEN_MEASURE_REPORT", self.report)
            .env("BALD_EMSCRIPTEN_MEASURE_SAMPLES", self.samples.to_string());
    }

    pub(super) fn initialize_runtime_report(&self, lto: Option<&str>, threads: Option<u32>) {
        let package = self.linker.parent().unwrap().parent().unwrap().join("package.json");
        let manifest =
            package.is_file().then(|| serde_json::from_slice::<Value>(&fs::read(&package).unwrap()).unwrap());
        let clang = checked(
            self.sdk.command(self.work, self.sdk.llvm.join("clang")).arg("--version"),
            &self.work.join("clang-version.log"),
        );
        let kernel = checked(Command::new("uname").arg("-r"), &self.work.join("kernel-version.log"));
        let info = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
        let cpu = info
            .lines()
            .filter_map(|line| line.split_once(':'))
            .find_map(|(key, value)| (key.trim() == "model name").then(|| value.trim()))
            .unwrap_or("unknown");
        save(
            self.report,
            &json!({
                "sdk_clang": clang.trim(),
                "package_manifest_sha256": manifest.as_ref().map(|_| digest(&package)),
                "package_llvm_version": manifest.as_ref().map(|p| &p["llvm_version"]),
                "kernel": kernel.trim(),
                "cpu_affinity": cpu_affinity(),
                "samples": self.samples,
                "threads": threads,
                "cpu": cpu,
                "lto": lto,
                "metric": "retired user-mode instructions and separately measured elapsed seconds",
                "scope": "linker and descendants; identical inputs; fresh outputs; warm input cache; excludes compiler and Binaryen",
                "runs": [],
            }),
        );
    }
}

#[cfg(target_os = "linux")]
pub(super) fn cpu_affinity() -> Option<Vec<usize>> {
    let mut mask = std::mem::MaybeUninit::<libc::cpu_set_t>::zeroed();
    // The kernel initializes the mask on a successful call.
    unsafe {
        if libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), mask.as_mut_ptr()) != 0 {
            return None;
        }
        let mask = mask.assume_init();
        Some((0..libc::CPU_SETSIZE as usize).filter(|cpu| libc::CPU_ISSET(*cpu, &mask)).collect())
    }
}

#[cfg(not(target_os = "linux"))]
pub(super) fn cpu_affinity() -> Option<Vec<usize>> {
    None
}
