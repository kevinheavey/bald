use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use bald_test_support_relink_program::rng::Rng;
use serde_json::{Value, json};

use super::{canonical_linkers, checked, digest, directory, logged, required_path, save, sha, tool};

const COUNT: usize = 12;
const SUPPORT: [&str; 6] = ["root", "weak0", "weak1", "strong", "wrapped", "wrapper"];

struct Corpus {
    path: PathBuf,
    roots: [usize; 4],
    weak_values: [u32; 2],
    expected: u32,
}

impl Corpus {
    fn generate(path: PathBuf, rng: &mut Rng) -> Self {
        fs::create_dir_all(&path).unwrap();
        let mut values = [0; COUNT];
        for i in 0..COUNT {
            let mut available: Vec<_> = (0..i).collect();
            rng.shuffle(&mut available);
            available.truncate(rng.range(1, 4) as usize);
            let mut source = String::new();
            for dependency in &available {
                writeln!(source, "extern int f{dependency}(void);").unwrap();
            }
            let value = rng.range(1, 32);
            values[i] = value + available.iter().map(|&dependency| values[dependency]).sum::<u32>();
            write!(source, "extern int common; int f{i}(void) {{ return {value}").unwrap();
            for dependency in available {
                write!(source, "+f{dependency}()").unwrap();
            }
            source.push_str("; }\n");
            fs::write(path.join(format!("f{i}.c")), source).unwrap();
        }
        let mut candidates: Vec<_> = (0..COUNT).collect();
        rng.shuffle(&mut candidates);
        let roots: [usize; 4] = candidates[..4].try_into().unwrap();
        let mut weak_values = [rng.range(1, 50), rng.range(51, 100)];
        rng.shuffle(&mut weak_values);
        let [weak0, weak1] = weak_values;
        let mut root = String::new();
        for i in roots {
            writeln!(root, "extern int f{i}(void);").unwrap();
        }
        let functions: Vec<_> = roots.iter().map(|i| format!("f{i}")).collect();
        writeln!(root,
            "extern int choice(void),weak(void),wrapped(int); extern int common;\n\
             static int (*volatile table[])(void)={{{}}};\n\
             int result(void){{common=11;int s=common+choice()+weak()+wrapped(5);for(int i=0;i<4;i++)s+=table[i]();return s;}}",
            functions.join(",")
        ).unwrap();
        for (name, text) in [
            ("root", root),
            (
                "weak0",
                format!(
                    "__attribute__((weak)) int weak(void){{return {weak0};}}\n__attribute__((weak)) int choice(void){{return -1000;}}"
                ),
            ),
            ("weak1", format!("__attribute__((weak)) int weak(void){{return {weak1};}}")),
            ("strong", "int choice(void){return 42;} int common=0;".into()),
            ("wrapped", "int wrapped(int x){return x*3;}".into()),
            (
                "wrapper",
                "extern int __real_wrapped(int); int __wrap_wrapped(int x){return __real_wrapped(x)+7;}".into(),
            ),
            ("dead", "int result(void){return -1;} int unrelated(void){return -2;}".into()),
        ] {
            fs::write(path.join(format!("{name}.c")), format!("{text}\n")).unwrap();
        }
        let expected = 11 + 42 + weak0 + 22 + roots.into_iter().map(|i| values[i]).sum::<u32>();
        Self { path, roots, weak_values, expected }
    }

    fn sources(&self) -> impl Iterator<Item = (String, PathBuf)> + '_ {
        (0..COUNT).map(|i| format!("f{i}")).chain(SUPPORT.into_iter().chain(["dead"]).map(str::to_owned)).map(|name| {
            let path = self.path.join(format!("{name}.c"));
            (name, path)
        })
    }
}

struct Tools {
    clang: OsString,
    ar: OsString,
    reference: PathBuf,
    candidates: Vec<PathBuf>,
    backend: PathBuf,
    node: OsString,
}

fn command(tool: impl AsRef<std::ffi::OsStr>) -> Command {
    let mut command = Command::new(tool);
    command.env("BALD_THREADS", "2").env_remove("BALD_LTO_ADAPTER");
    command
}

impl Tools {
    fn link(&self, index: usize, width: u32, wrap: bool) -> Command {
        let mut command = command(if index == 0 { &self.reference } else { &self.candidates[index - 1] });
        command
            .args(["--no-entry", "--export=result", "--threads=2", "--thinlto-jobs=2", "-m"])
            .arg(format!("wasm{width}"));
        if wrap {
            command.arg("--wrap=wrapped");
        }
        if index != 0 {
            let mut backend = OsString::from("--lto-backend=");
            backend.push(&self.backend);
            command.arg(backend);
        }
        command
    }
}

struct Variant {
    name: String,
    final_linker: usize,
    partial: Option<usize>,
}

fn variants(count: usize) -> Vec<Variant> {
    let mut variants = vec![Variant { name: "lld-direct".into(), final_linker: 0, partial: None }];
    for i in 1..=count {
        for (suffix, final_linker, partial) in
            [("direct", i, None), ("partial", i, Some(i)), ("lld-partial", i, Some(0)), ("to-lld", 0, Some(i))]
        {
            variants.push(Variant { name: format!("{i}-{suffix}"), final_linker, partial });
        }
    }
    variants
}

struct Campaign {
    tools: Tools,
    variants: Vec<Variant>,
    js: PathBuf,
    report_path: PathBuf,
    report: Value,
}

impl Campaign {
    fn run_mode(&mut self, seed: u64, corpus: &Corpus, rng: &mut Rng, width: u32, mode: &str) {
        let work = corpus.path.join(format!("{width}-{mode}"));
        fs::create_dir_all(&work).unwrap();
        for (name, source) in corpus.sources() {
            let mut compiler = command(&self.tools.clang);
            compiler.arg(format!("--target=wasm{width}-unknown-unknown")).args([
                "-O2",
                "-ffunction-sections",
                "-fdata-sections",
            ]);
            if mode != "native" {
                compiler.arg(format!("-flto={mode}"));
            }
            checked(
                compiler.arg("-c").arg(source).arg("-o").arg(work.join(format!("{name}.o"))),
                &work.join(format!("{name}-compile.log")),
            );
        }
        let mut order: Vec<_> = (0..COUNT).collect();
        rng.shuffle(&mut order);
        let mut archives = Vec::new();
        for index in 0..2 {
            let archive = work.join(format!("group{index}.a"));
            if archive.exists() {
                fs::remove_file(&archive).unwrap();
            }
            let mut ar = command(&self.tools.ar);
            ar.arg("rcs").arg(&archive).args(order.iter().skip(index).step_by(2).map(|i| work.join(format!("f{i}.o"))));
            if index == 0 {
                ar.arg(work.join("dead.o"));
            }
            checked(&mut ar, &work.join(format!("archive{index}.log")));
            archives.push(archive);
        }
        rng.shuffle(&mut archives);
        self.report["archive_orders"].as_array_mut().unwrap().push(json!({
            "seed": seed, "width": width, "mode": mode, "members": order,
            "archives": archives.iter().map(|p| p.file_name().unwrap()).collect::<Vec<_>>(),
        }));
        let inputs: Vec<_> = SUPPORT.into_iter().map(|name| work.join(format!("{name}.o"))).chain(archives).collect();
        for variant in &self.variants {
            let mut final_link = self.tools.link(variant.final_linker, width, variant.partial.is_none());
            if let Some(partial) = variant.partial {
                let combined = work.join(format!("{}.o", variant.name));
                checked(
                    self.tools.link(partial, width, true).arg("-r").args(&inputs).arg("-o").arg(&combined),
                    &work.join(format!("{}-partial.log", variant.name)),
                );
                // The partial link already applied --wrap.
                final_link.arg(combined);
            } else {
                final_link.args(&inputs);
            }
            let image = work.join(format!("{}.wasm", variant.name));
            checked(final_link.arg("-o").arg(&image), &work.join(format!("{}-final.log", variant.name)));
            let runtime_log = work.join(format!("{}-runtime.log", variant.name));
            let result = checked(command(&self.tools.node).arg(&self.js).arg(&image), &runtime_log);
            let actual: u32 = result.trim().parse().unwrap();
            assert_eq!(actual, corpus.expected, "{}", runtime_log.display());
            self.report["runs"].as_array_mut().unwrap().push(json!({
                "seed": seed, "width": width, "mode": mode, "variant": variant.name,
                "expected": corpus.expected, "actual": actual, "sha256": digest(&image),
            }));
            save(&self.report_path, &self.report);
        }
        for index in 0..=self.tools.candidates.len() {
            let mut link = self.tools.link(index, width, true);
            let log = work.join(format!("duplicate-{index}.log"));
            let result = logged(
                link.args(&inputs).arg(work.join("dead.o")).arg("-o").arg(work.join(format!("duplicate-{index}.wasm"))),
                &log,
                None,
            );
            let stderr = String::from_utf8_lossy(&result.stderr);
            let diagnostic = stderr.to_lowercase();
            assert!(
                !result.status.success()
                    && ["duplicate symbol", "duplicate lto symbol"]
                        .iter()
                        .any(|pattern| diagnostic.split(pattern).skip(1).any(|suffix| {
                            suffix.trim_start_matches(':').split_whitespace().next() == Some("result")
                        })),
                "{}",
                log.display()
            );
            self.report["negative_controls"].as_array_mut().unwrap().push(json!({
                "seed": seed, "width": width, "mode": mode, "linker": index,
                "exit": result.status.code(), "diagnostic": stderr.trim(),
            }));
        }
        save(&self.report_path, &self.report);
        println!("PASS seed={seed} wasm{width} {mode}");
    }
}

#[test]
#[ignore = "requires Bald, LLVM tools, a matching Wasm LTO backend, and Node"]
fn seeded_archive_resolution_and_partial_interoperability() {
    let root = directory("BALD_WASM_RESOLUTION_DIRECTORY", "bald-wasm-resolution-");
    let seeds: u64 = std::env::var("BALD_WASM_RESOLUTION_SEEDS").map_or(8, |value| value.parse().unwrap());
    assert!(seeds > 0, "seeds must be positive");
    let tools = Tools {
        clang: tool("CLANG", "clang"),
        ar: tool("LLVM_AR", "llvm-ar"),
        reference: required_path("BALD_TEST_WASM_REFERENCE"),
        candidates: canonical_linkers(),
        backend: required_path("BALD_TEST_WASM_BACKEND").canonicalize().unwrap(),
        node: tool("NODE", "node"),
    };
    let backend: Value = serde_json::from_slice(&fs::read(tools.backend.join("backend.json")).unwrap()).unwrap();
    let js = root.join("run.cjs");
    fs::write(&js, "const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync(process.argv[2]));console.log(new WebAssembly.Instance(m,{}).exports.result());\n").unwrap();
    let backend_hashes: BTreeMap<_, _> = ["library", "helper"]
        .into_iter()
        .map(|key| (key, digest(&tools.backend.join(backend[key].as_str().unwrap()))))
        .collect();
    let report = json!({
        "status": "running", "seeds": seeds, "runs": [], "negative_controls": [], "sources": {}, "archive_orders": [],
        "clang": checked(command(&tools.clang).arg("--version"), &root.join("clang.log")).trim(),
        "node": checked(command(&tools.node).arg("--version"), &root.join("node.log")).trim(),
        "linkers": std::iter::once(&tools.reference).chain(&tools.candidates)
            .map(|p| (p.to_str().unwrap(), digest(p))).collect::<BTreeMap<_,_>>(),
        "test_source_sha256": sha(include_bytes!("resolution.rs")),
        "backend": {"manifest": backend, "sha256": backend_hashes},
    });
    let mut campaign = Campaign {
        variants: variants(tools.candidates.len()),
        tools,
        js,
        report_path: root.join("results.json"),
        report,
    };
    save(&campaign.report_path, &campaign.report);
    for seed in 0..seeds {
        let mut rng = Rng::new(seed);
        let corpus = Corpus::generate(root.join(format!("seed-{seed}")), &mut rng);
        campaign.report["sources"][seed.to_string()] = json!({
            "sha256": corpus.sources().map(|(name, source)| (format!("{name}.c"), digest(&source))).collect::<BTreeMap<_,_>>(),
            "roots": corpus.roots, "weak_values": corpus.weak_values, "expected": corpus.expected,
        });
        for width in [32, 64] {
            for mode in ["native", "full", "thin"] {
                campaign.run_mode(seed, &corpus, &mut rng, width, mode);
            }
        }
    }
    let expected = usize::try_from(seeds).unwrap() * 6;
    assert_eq!(campaign.report["runs"].as_array().unwrap().len(), expected * campaign.variants.len());
    assert_eq!(
        campaign.report["negative_controls"].as_array().unwrap().len(),
        expected * (1 + campaign.tools.candidates.len())
    );
    campaign.report["status"] = json!("passed");
    save(&campaign.report_path, &campaign.report);
}
