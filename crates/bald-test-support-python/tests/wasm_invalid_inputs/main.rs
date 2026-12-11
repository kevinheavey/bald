#![cfg(target_os = "linux")]

use std::env;
use std::fs;
use std::os::unix::process::{CommandExt as _, ExitStatusExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::{Value, json};

mod corpus;

use corpus::{Case, Expected, MAGIC};

const MARKER: &[u8] = b"existing output must survive a failed link\n";
const WALL_SECONDS: u64 = 10;
const CPU_SECONDS: libc::rlim_t = 5;
const ADDRESS_SPACE: libc::rlim_t = 2 * 1024 * 1024 * 1024;

fn digest(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn absolute(variable: &str) -> Option<PathBuf> {
    env::var_os(variable).map(|value| std::path::absolute(value).unwrap())
}

struct Tool {
    label: String,
    linker: PathBuf,
    reference: bool,
}

fn tools() -> Vec<Tool> {
    let reference = absolute("BALD_TEST_WASM_REFERENCE").unwrap_or_else(|| reference_lld_path(Flavor::WasmLd));
    let mut tools = vec![Tool { label: "reference".into(), linker: reference, reference: true }];
    let linkers = env::var_os("BALD_TEST_WASM_LINKERS").expect("set BALD_TEST_WASM_LINKERS");
    tools.extend(env::split_paths(&linkers).enumerate().map(|(index, linker)| {
        let linker = std::path::absolute(linker).unwrap();
        let label = format!("{index}-{}", linker.file_name().unwrap().to_string_lossy());
        Tool { label, linker, reference: false }
    }));
    assert!(tools.len() > 1, "supply at least one Bald executable");
    tools
}

fn set_limits(command: &mut Command) {
    // SAFETY: The child hook only calls setrlimit before exec. The limits
    // apply to the fixture link and its descendants.
    unsafe {
        command.pre_exec(|| {
            for (resource, value) in
                [(libc::RLIMIT_CORE, 0), (libc::RLIMIT_AS, ADDRESS_SPACE), (libc::RLIMIT_CPU, CPU_SECONDS)]
            {
                let limit = libc::rlimit { rlim_cur: value, rlim_max: value };
                if libc::setrlimit(resource, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
}

struct Campaign {
    report: Value,
}

impl Campaign {
    fn new(tools: &[Tool]) -> Self {
        let identities: serde_json::Map<_, _> = tools
            .iter()
            .map(|tool| {
                let bytes = fs::read(&tool.linker).unwrap_or_else(|error| panic!("{:?}: {error}", tool.linker));
                (tool.label.clone(), json!({"path": tool.linker, "sha256": digest(&bytes)}))
            })
            .collect();
        Self {
            report: json!({
                "status": "running",
                "limits": {"wall_seconds": WALL_SECONDS, "cpu_seconds": CPU_SECONDS, "address_space_bytes": ADDRESS_SPACE},
                "tools": identities,
                "runs": [], "failures": [], "reference_observations": [],
            }),
        }
    }

    fn save(&self, path: &Path) {
        fs::write(path, format!("{:#}\n", self.report)).unwrap();
    }

    fn check(&mut self, work: &Path, width: u32, case: &Case, tool: &Tool, partial: bool) -> Option<Vec<u8>> {
        let suffix = if case.data.starts_with(b"!<") { "a" } else { "o" };
        let input = work.join(format!("{}.{suffix}", case.name));
        let output = work.join(format!("{}.output", tool.label));
        fs::write(&input, &case.data).unwrap();
        fs::write(&output, MARKER).unwrap();
        let must_reject = match case.expected {
            Expected::Valid => Some(false),
            Expected::Invalid => Some(true),
            Expected::InvalidFinal => Some(!partial),
            Expected::Observe => None,
        };
        let mut command = Command::new(&tool.linker);
        command
            .args([
                "-m",
                if width == 64 { "wasm64" } else { "wasm32" },
                "--no-entry",
                "--no-gc-sections",
                "--threads=2",
            ])
            .envs([("BALD_THREADS", "2"), ("LLVM_DISABLE_SYMBOLIZATION", "1")]);
        if partial {
            command.arg("-r");
        }
        command.arg(&input).arg("-o").arg(&output);
        set_limits(&mut command);
        let mut row = json!({
            "width": width, "case": case.name, "tool": tool.label, "partial": partial,
            "must_reject": must_reject, "input_sha256": digest(&case.data),
        });
        let (result, timeout) = output_with_timeout(&mut command, Duration::from_secs(WALL_SECONDS));
        let mut image = None;
        let reason = if timeout {
            row["timeout"] = json!(true);
            Some("timeout")
        } else {
            let code = result.status.code().unwrap_or_else(|| -result.status.signal().unwrap());
            let stderr = String::from_utf8_lossy(&result.stderr);
            let lower = stderr.to_lowercase();
            let contents = fs::read(output).ok();
            let preserved = contents.as_deref() == Some(MARKER);
            let output_is_wasm = contents.as_deref().is_some_and(|bytes| bytes.starts_with(MAGIC));
            row["exit"] = json!(code);
            row["diagnostic"] = json!(stderr.chars().take(2000).collect::<String>());
            row["preserved"] = json!(preserved);
            if code == 0 {
                image = contents;
            }
            if code < 0
                || ["panicked at", "stack dump", "stack overflow", "memory allocation of"]
                    .iter()
                    .any(|word| lower.contains(word))
            {
                Some("crash")
            } else if code != 0 && !preserved {
                Some("failed link changed output")
            } else if code != 0 && stderr.trim().is_empty() {
                Some("missing diagnostic")
            } else if !tool.reference
                && matches!(case.name.as_str(), "invalid-defined-function" | "invalid-relocation-symbol")
                && !stderr.contains(input.to_string_lossy().as_ref())
            {
                Some("diagnostic omits input name")
            } else if must_reject == Some(true) && code == 0 {
                Some("accepted invalid input for this output mode")
            } else if must_reject == Some(false) && code != 0 {
                Some("rejected valid control")
            } else if code == 0 && !output_is_wasm {
                Some("missing Wasm output")
            } else {
                None
            }
        };
        if let Some(reason) = reason {
            let argv: Vec<_> = std::iter::once(command.get_program())
                .chain(command.get_args())
                .map(|arg| arg.to_string_lossy())
                .collect();
            let mut finding = row.clone();
            finding["reason"] = json!(reason);
            finding["command"] = json!(argv);
            let bucket = if tool.reference {
                "reference_observations"
            } else {
                println!("FAIL {} {} {} {reason}", tool.label, case.name, if partial { "partial" } else { "final" });
                "failures"
            };
            self.report[bucket].as_array_mut().unwrap().push(finding);
        }
        self.report["runs"].as_array_mut().unwrap().push(row);
        image
    }
}

#[test]
#[ignore = "requires the candidate Wasm linker binaries and a Linux host"]
fn wasm_invalid_input_atomicity() {
    let work = absolute("BALD_TEST_WASM_INVALID_DIR").expect("set BALD_TEST_WASM_INVALID_DIR");
    fs::create_dir_all(&work).unwrap();
    let work = work.canonicalize().unwrap();
    let tools = tools();
    let path = work.join("results.json");
    let mut campaign = Campaign::new(&tools);
    campaign.save(&path);
    for width in [32, 64] {
        let case_dir = work.join(width.to_string());
        fs::create_dir_all(&case_dir).unwrap();
        for case in corpus::cases(width == 64) {
            let modes = if case.expected == Expected::Observe {
                &[case.data.len().is_multiple_of(2)][..]
            } else {
                &[false, true][..]
            };
            for tool in &tools {
                for &partial in modes {
                    let output = campaign.check(&case_dir, width, &case, tool, partial);
                    if case.expected == Expected::InvalidFinal
                        && partial
                        && let Some(data) = output
                    {
                        let final_case = Case {
                            name: format!("{}-after-{}-partial", case.name, tool.label),
                            data,
                            expected: Expected::Invalid,
                        };
                        campaign.check(&case_dir, width, &final_case, tool, false);
                    }
                }
            }
            campaign.save(&path);
        }
        println!("Finished width {width}");
    }
    let failures = campaign.report["failures"].as_array().unwrap().len();
    let cases = campaign.report["runs"].as_array().unwrap().len();
    campaign.report["status"] = json!(if failures == 0 { "passed" } else { "failed" });
    campaign.save(&path);
    println!("{cases} cases; {failures} failures");
    assert_eq!(failures, 0, "see {}", path.display());
}
