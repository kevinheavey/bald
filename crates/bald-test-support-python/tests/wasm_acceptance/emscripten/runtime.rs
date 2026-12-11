use std::fs;
use std::path::Path;
use std::process::Output;

use serde_json::{Value, json};

use super::super::{absolute, canonical_linkers, checked, logged, save};
use super::{Measurement, Sdk, Width, expect_stdout, partial_links, positive, work_directory};

const C: &str = r#"
#include <stdio.h>
#include <stdlib.h>
int main(){int *p=malloc(16);p[0]=42;printf("answer=%d\n",p[0]);free(p);}
"#;

const EM_JS: &str = r#"
#include <emscripten.h>
#include <stdio.h>
EM_JS(int, twice, (int n), { return n*2; });
int main(){printf("answer=%d\n",twice(21));}
"#;

const CPP: &str = r#"
#include <iostream>
#include <vector>
#include <numeric>
int main(){std::vector<int> v{1,2,3,4,5,6};std::cout<<"answer="<<std::accumulate(v.begin(),v.end(),0)*2<<"\n";}
"#;

const ARCHIVE: &str = r#"
#include <stdio.h>
extern int library_answer(void);
int main(){printf("answer=%d\n",library_answer());}
"#;

const EXCEPTIONS: &str = r#"
#include <iostream>
#include <stdexcept>
int main(){try{throw std::runtime_error("answer=42");}catch(const std::exception& e){std::cout<<e.what()<<"\n";}}
"#;

const MEMORY64_C: &str = r#"
#include <stdio.h>
#include <stdlib.h>
int main(){long *p=malloc(16);p[0]=42;printf("answer=%ld\n",p[0]);free(p);}
"#;

const PTHREAD_TLS: &str = r#"
#include <pthread.h>
#include <stdio.h>
static _Thread_local int value = 17;
static _Thread_local int zero;
static void *worker(void *arg) {
    if (value != 17 || zero != 0) return (void *)1;
    value = 42; zero = 9;
    return (void *)(long)value;
}
int main(void) {
    value = 41; zero = 3;
    pthread_t thread; void *result;
    if (pthread_create(&thread, 0, worker, 0) || pthread_join(thread, &result)) return 1;
    if (value != 41 || zero != 3 || (long)result != 42) return 2;
    puts("answer=42");
}
"#;

struct Case {
    name: &'static str,
    source: &'static str,
    extension: &'static str,
    flags: &'static [&'static str],
    width: Width,
}

fn cases() -> Vec<Case> {
    const PTHREAD_FLAGS: &[&str] = &["-pthread", "-sPTHREAD_POOL_SIZE=2", "-sEXIT_RUNTIME=1"];
    [
        ("c", C, "c", &[][..], Width::Wasm32),
        ("em_js", EM_JS, "c", &[][..], Width::Wasm32),
        ("cpp", CPP, "cpp", &[][..], Width::Wasm32),
        ("archive", ARCHIVE, "c", &[][..], Width::Wasm32),
        ("exceptions", EXCEPTIONS, "cpp", &["-fwasm-exceptions"][..], Width::Wasm32),
        ("memory64_c", MEMORY64_C, "c", &[][..], Width::Wasm64),
        ("pthread_tls", PTHREAD_TLS, "c", PTHREAD_FLAGS, Width::Wasm32),
        ("cpp_memory64", CPP, "cpp", &[][..], Width::Wasm64),
        ("archive_memory64", ARCHIVE, "c", &[][..], Width::Wasm64),
        ("exceptions_memory64", EXCEPTIONS, "cpp", &["-fwasm-exceptions"][..], Width::Wasm64),
        ("pthread_tls_memory64", PTHREAD_TLS, "c", PTHREAD_FLAGS, Width::Wasm64),
    ]
    .into_iter()
    .map(|(name, source, extension, flags, width)| Case { name, source, extension, flags, width })
    .collect()
}

struct Runtime<'a> {
    sdk: &'a Sdk,
    work: &'a Path,
    llvm: &'a Path,
    real: Option<&'a Path>,
    lto: Option<&'a str>,
    measurement: Option<&'a Measurement<'a>>,
    threads: Option<u32>,
}

impl Runtime<'_> {
    fn node(&self, width: Width, script: &str, args: &[&str]) -> Output {
        let wide = width.bits() == 64;
        let node = self.sdk.node();
        let memory64_flag = wide
            && checked(self.sdk.command(self.work, &node).arg("--v8-options"), &self.work.join("node-options.log"))
                .contains("--experimental-wasm-memory64");
        let flags = memory64_flag.then_some("--experimental-wasm-memory64");
        self.sdk.run_node(self.work, &node, flags.into_iter().chain([script]).chain(args.iter().copied()))
    }

    fn compile_archive(&self, case: &Case, flags: &[&str], lto_flags: &[String]) -> String {
        let mut objects = Vec::new();
        for (unit, source) in [
            ("provider", "extern int library_value(void); int library_answer(void){return library_value()*2;}"),
            ("value", "int library_value(void){return 21;}"),
            (
                "unused",
                "extern void missing(void); __attribute__((constructor)) static void unused_ctor(void){missing();}",
            ),
        ] {
            let input = format!("{}-{unit}.c", case.name);
            let output = format!("{}-{unit}.o", case.name);
            fs::write(self.work.join(&input), source).unwrap();
            checked(
                self.sdk
                    .compile(self.work, self.llvm, self.real, "emcc")
                    .args(lto_flags.iter().filter(|flag| !flag.starts_with("-Wl,")))
                    .args(flags)
                    .args(["-c", &input, "-o", &output]),
                &self.work.join(format!("{output}.log")),
            );
            objects.push(output);
        }
        let archive = format!("{}.a", case.name);
        checked(
            self.sdk.command(self.work, self.sdk.tool("emar")).args(["rcs", &archive]).args(objects),
            &self.work.join(format!("{archive}.log")),
        );
        archive
    }

    fn run(&self, case: &Case) {
        let name = case.name;
        let input = format!("{name}.{}", case.extension);
        let script = format!("{name}.js");
        fs::write(self.work.join(&input), case.source).unwrap();
        // The SDK assumes stack-last by default at -O2. Select the layout explicitly.
        let lto_flags = self.lto.map_or_else(Vec::new, |mode| {
            vec!["-O2".into(), "-Wl,--stack-first".into(), format!("-flto={mode}"), "-Wl,--thinlto-jobs=2".into()]
        });
        let mut flags = case.flags.to_vec();
        flags.extend(case.width.flags());
        let archive = name.starts_with("archive").then(|| self.compile_archive(case, &flags, &lto_flags));
        let compiler = if case.extension == "cpp" { "em++" } else { "emcc" };
        let mut command = self.sdk.compile(self.work, self.llvm, self.real, compiler);
        command
            .args([&input, "-sENVIRONMENT=node"])
            .args(&lto_flags)
            .args(flags)
            .args(&archive)
            .args(["-o", &script])
            .env("BALD_EMCC_CASE", name);
        if let Some(threads) = self.threads {
            command.arg(format!("-Wl,--threads={threads}"));
        }
        if let Some(measurement) = self.measurement {
            measurement.environment(&mut command);
        }
        checked(&mut command, &self.work.join(format!("{name}.log")));
        let output = self.node(case.width, &script, &[]);
        expect_stdout(&output, "answer=42");
        eprintln!("PASS: Emscripten runtime {name}");

        if let Some(measurement) = self.measurement {
            checked(command.env("BALD_EMCC_USE_REFERENCE", "1"), &self.work.join(format!("{name}-lld.log")));
            let reference = self.node(case.width, &script, &[]);
            expect_stdout(&reference, "answer=42");
            assert_eq!(reference.stdout, output.stdout, "{name}: reference output");
            let mut report: Value = serde_json::from_slice(&fs::read(measurement.report).unwrap()).unwrap();
            for record in report["runs"].as_array_mut().unwrap() {
                if record["case"] == name {
                    record["runtime_verified"] = json!(["bald", "lld"]);
                }
            }
            save(measurement.report, &report);
        }
    }

    fn signature_recovery(&self) {
        fs::write(
            self.work.join("signature-provider.c"),
            "__attribute__((noinline)) int mismatched(int x){return x+1;} int good(void){return mismatched(41);}",
        )
        .unwrap();
        fs::write(
            self.work.join("signature-caller.c"),
            r#"#include <stdio.h>
extern int mismatched(void); extern int good(void);
int main(int argc,char **argv){if(argc>1)return mismatched();printf("answer=%d\n",good());return 0;}
"#,
        )
        .unwrap();
        for width in Width::ALL {
            let script = format!("signature-{}.js", width.bits());
            let log = self.work.join(format!("signature-{}.log", width.bits()));
            let linked = logged(
                self.sdk.compile(self.work, self.llvm, self.real, "emcc").args(width.flags()).args([
                    "signature-provider.c",
                    "signature-caller.c",
                    "-sENVIRONMENT=node",
                    "-o",
                    &script,
                ]),
                &log,
                None,
            );
            assert!(linked.status.success(), "signature link failed, see {}", log.display());
            assert!(
                String::from_utf8_lossy(&linked.stderr).contains("function signature mismatch"),
                "{}",
                log.display()
            );

            expect_stdout(&self.node(width, &script, &[]), "answer=42");
            let trapped = self.node(width, &script, &["bad"]);
            let error = String::from_utf8_lossy(&trapped.stderr);
            assert!(!trapped.status.success() && error.contains("unreachable"), "{error}");
            eprintln!("PASS: signature recovery wasm{}", width.bits());
        }
    }
}

#[test]
#[ignore = "requires a pinned Emscripten SDK, Node, and Bald linkers"]
fn static_runtime() {
    let sdk = Sdk::from_environment();
    let linkers = canonical_linkers();
    let root = work_directory("runtime");
    let modes = std::env::var("BALD_EMSCRIPTEN_LTO_MODES").unwrap_or_else(|_| "native".into());
    let passes = std::env::var("BALD_EMSCRIPTEN_LINK_MODES").ok();
    let requested = std::env::var("BALD_EMSCRIPTEN_CASES").ok();
    let mut selected = cases();
    if let Some(names) = &requested {
        for name in names.split(',') {
            assert!(selected.iter().any(|case| case.name == name), "unknown Emscripten runtime case {name:?}");
        }
        selected.retain(|case| names.split(',').any(|name| name == case.name));
    }
    let report = std::env::var_os("BALD_EMSCRIPTEN_INSTRUCTIONS").map(absolute);
    let samples = positive("BALD_EMSCRIPTEN_SAMPLES").unwrap_or(3);
    let threads = positive("BALD_EMSCRIPTEN_LINKER_THREADS");
    if report.is_some() {
        assert!(
            linkers.len() == 1 && !modes.contains(',') && passes.as_deref().is_none_or(|p| p == "direct"),
            "instruction reports require one linker, one build mode, and direct linking",
        );
    }
    for mode in modes.split(',') {
        let lto = match mode {
            "native" => None,
            "full" | "thin" => Some(mode),
            _ => panic!("unknown Emscripten build mode {mode:?}"),
        };
        let default_passes = if lto.is_some() || report.is_some() { "direct" } else { "direct,partial" };
        for partial in partial_links(passes.as_deref().unwrap_or(default_passes)) {
            let pass = if partial { "partial" } else { "direct" };
            for (index, linker) in linkers.iter().enumerate() {
                let work = root.join(format!("{index}-{mode}-{pass}"));
                fs::create_dir_all(&work).unwrap();
                let measurement =
                    report.as_deref().map(|report| Measurement::new(&sdk, &work, linker, report, samples));
                let llvm = if let Some(measurement) = &measurement {
                    measurement.initialize_runtime_report(lto, threads);
                    let llvm = work.join("llvm");
                    sdk.overlay(&llvm, &measurement.shim);
                    llvm
                } else {
                    sdk.tools(&work, linker, partial)
                };
                let runtime = Runtime {
                    sdk: &sdk,
                    work: &work,
                    llvm: &llvm,
                    real: partial.then_some(linker),
                    lto,
                    measurement: measurement.as_ref(),
                    threads,
                };
                for case in &selected {
                    runtime.run(case);
                }
                if !partial && lto.is_none() && report.is_none() && requested.is_none() {
                    runtime.signature_recovery();
                }
            }
        }
    }
}
