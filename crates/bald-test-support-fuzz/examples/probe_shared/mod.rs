//! Layout-independent differential linking. The same archive and objects go to
//! both linkers. A case is removed only after every applicable mode agreed.
mod generate;
mod image;

use crate::probe_cli::Options;
use anyhow::Result;
use bald_test_support_fuzz::{Rng, checked, reference_gnu_ld, run, which};
use bald_test_support_lld::{Flavor, reference_lld_path};
use generate::{Object, sources};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Elf,
    Pe,
    Macho,
}
type Tables = BTreeMap<String, Vec<String>>;
type Outcome = Result<Tables, String>;

fn failure(code: Option<i32>, err: &str) -> String {
    let unexpected = !matches!(code, Some(1..=100 | 102..=123 | 125)) || err.contains("panicked");
    let prefix = if unexpected { format!("ABNORMAL:{}:", code.unwrap_or(-1)) } else { "FAIL:".into() };
    let lines = err.trim().lines().filter(|s| !s.contains("warning")).collect::<Vec<_>>().join(" ");
    prefix + &lines.chars().take(200).collect::<String>()
}
fn compare(reference: &Outcome, candidate: &Outcome, gnu_pie: bool) -> Vec<Value> {
    let (Ok(a), Ok(b)) = (reference, candidate) else {
        let describe = |v: &Outcome| v.as_ref().err().cloned().unwrap_or_else(|| "ok".into());
        let left = describe(reference);
        let right = describe(candidate);
        if left.starts_with("ABNORMAL:") || right.starts_with("ABNORMAL:") {
            return vec![json!(["rc", left, right])];
        }
        // Bald refuses a PC-relative reference to a locally bound undefined
        // weak in PIC output, which lld links to the load address
        // (clanker-docs/compatibility.md).
        if reference.is_err() == candidate.is_err()
            || left.contains("non-copyable protected")
            || right.contains("(undefined weak, so 0) in PIC output")
        {
            return vec![];
        }
        return vec![json!(["rc", left, right])];
    };
    let mut found = vec![];
    for key in a.keys().chain(b.keys().filter(|k| !a.contains_key(*k))) {
        let (left, right) = (a.get(key), b.get(key));
        if left == right {
            continue;
        }
        let differences = match (left, right) {
            (Some(x), Some(y)) if x.len() != y.len() => vec![json!(["length", x.len(), y.len()])],
            (Some(x), Some(y)) => x
                .iter()
                .zip(y)
                .enumerate()
                .filter(|(_, (s, t))| s != t && !(gnu_pie && s.as_str() == "0"))
                .take(5)
                .map(|(i, (s, t))| json!([i, s, t]))
                .collect(),
            _ => vec![json!([left, right])],
        };
        if !differences.is_empty() {
            let id = key.parse::<usize>().map_or_else(|_| json!(key), |n| json!(n));
            found.push(json!([id, differences]));
        }
    }
    found
}

struct Campaign {
    fmt: Format,
    options: Options,
    linker: Flavor,
    reference: PathBuf,
    gnu: Option<PathBuf>,
    modes: &'static [(&'static str, &'static str)],
}
impl Campaign {
    fn triple(&self) -> String {
        let arch = &self.options.arch;
        match self.fmt {
            Format::Pe => "x86_64-pc-windows-msvc".into(),
            Format::Macho => format!("{arch}-apple-macos11"),
            Format::Elf => match arch.as_str() {
                "ppc64le" => "powerpc64le-linux-gnu".into(),
                "ppc64" => "powerpc64-linux-gnu".into(),
                "arm" => "armv7-linux-gnueabihf".into(),
                "sparc64" => "sparcv9-linux-gnu".into(),
                _ => format!("{arch}-linux-gnu"),
            },
        }
    }
    fn assemble(&self, dir: &Path, objects: &[Object], rng: &mut Rng) -> Result<Vec<String>> {
        let mut files = vec![];
        let ext = if self.fmt == Format::Pe { "obj" } else { "o" };
        for (i, obj) in objects.iter().enumerate() {
            let src = format!("o{i}.s");
            let out = format!("o{i}.{ext}");
            fs::write(dir.join(&src), &obj.source)?;
            let mut cmd = Command::new("llvm-mc");
            cmd.current_dir(dir).arg("-filetype=obj").arg(format!("-triple={}", self.triple()));
            if self.options.arch == "riscv64" {
                cmd.arg("-mattr=+relax");
            }
            checked(cmd.args([&src, "-o", &out]), 30, false)?;
            files.push(out);
        }
        if self.fmt != Format::Elf {
            let macho = self.fmt == Format::Macho;
            let prefix = if macho { "_q" } else { "l" };
            let mut order: Vec<_> = (0..objects.len()).map(|i| format!("{prefix}{i}_0_0")).collect();
            let extra: &[&str] = if macho { &["_g0", "_g1", "_probe0"] } else { &["g0", "g1"] };
            order.extend(extra.iter().map(|s| s.to_string()));
            fs::write(dir.join("order.txt"), rng.sample(&order, extra.len()).join("\n") + "\n")?;
        }
        let (tool, name) = match self.fmt {
            Format::Elf => ("ar", "lib.a"),
            Format::Pe => ("llvm-ar", "members.lib"),
            Format::Macho => ("llvm-ar", "members.a"),
        };
        if self.fmt != Format::Elf || files.len() > 1 {
            checked(Command::new(tool).current_dir(dir).args(["rcs", name]).args(&files[1..]), 30, false)?;
        }
        Ok(files)
    }
    fn link(
        &self,
        dir: &Path,
        files: &[String],
        linker: &Path,
        mode: &str,
        who: &str,
        objects: &[Object],
    ) -> Result<Outcome> {
        let base = || {
            let mut cmd = Command::new(linker);
            cmd.current_dir(dir).env("BALD_CACHE", "0");
            cmd
        };
        let mut cmd = base();
        let output = match self.fmt {
            Format::Elf => {
                cmd.args(["-e", "0"]).args(mode.split_whitespace().filter(|x| !matches!(*x, "ARCH" | "RTHEN")));
                if mode.contains("ARCH") {
                    cmd.arg(&files[0]);
                    if files.len() > 1 {
                        cmd.arg("lib.a");
                    }
                } else if mode.contains("RTHEN") {
                    let reloc = format!("r.{who}.o");
                    let partial = run(base().arg("-r").args(files).arg("-o").arg(&reloc), 60)?;
                    if !partial.status.success() {
                        return Ok(Err(failure(partial.status.code(), &String::from_utf8_lossy(&partial.stderr))));
                    }
                    cmd.arg(reloc);
                } else {
                    cmd.args(files);
                }
                let out = format!("out.{who}");
                cmd.arg("-o").arg(&out);
                out
            }
            Format::Pe => {
                cmd.args(["/entry:start", "/subsystem:console", "/nodefaultlib", "/debug:symtab"]);
                if !mode.contains("LIB") {
                    for i in 0..files.len() {
                        cmd.arg(format!("/include:probe{i}"));
                    }
                }
                cmd.args(mode.split_whitespace().filter(|f| *f != "LIB"));
                if mode.contains("LIB") {
                    cmd.args(["o0.obj", "members.lib"]);
                } else {
                    cmd.args(files);
                }
                let out = format!("{who}.exe");
                cmd.arg(format!("/out:{out}"));
                out
            }
            Format::Macho => {
                cmd.args([
                    "-arch",
                    &self.options.arch,
                    "-platform_version",
                    "macos",
                    "11.0",
                    "11.0",
                    "-dylib",
                    "-no_fixup_chains",
                ]);
                cmd.args(mode.split_whitespace().filter(|f| *f != "LIB"));
                if mode.contains("LIB") {
                    cmd.args(["o0.o", "members.a"]);
                } else {
                    cmd.args(files);
                }
                let out = format!("{who}.dylib");
                cmd.arg("-o").arg(&out);
                out
            }
        };
        let result = run(&mut cmd, 60)?;
        if !result.status.success() {
            return Ok(Err(failure(result.status.code(), &String::from_utf8_lossy(&result.stderr))));
        }
        Ok(Ok(image::probes(&dir.join(output), objects, self.fmt, &self.options.arch)?))
    }
    fn case(&self, seed: u64) -> Result<Vec<Value>> {
        let mut rng = Rng::new(seed);
        let n = rng.int(1, 5);
        let arch = &self.options.arch;
        let objects = sources(&mut rng, n, self.fmt, arch);
        let name = match self.fmt {
            Format::Elf => format!("{arch}-{seed}"),
            Format::Pe => format!("pe-{seed}"),
            Format::Macho => format!("macho-{arch}-{seed}"),
        };
        let mut drivers = vec![self.linker.name()];
        if self.fmt == Format::Elf {
            drivers.push("ld.bfd");
        }
        let dir = self.options.case(&name, &drivers)?;
        let files = self.assemble(&dir, &objects, &mut rng)?;
        let mut found = vec![];
        let keep = (0..n)
            .map(|i| if arch == "x86_64" { format!("-u probe{i} -u cprobe{i}") } else { format!("-u probe{i}") })
            .collect::<Vec<_>>()
            .join(" ");
        for &(personality, mode) in self.modes {
            if self.fmt == Format::Elf && arch != "x86_64" && mode.contains("pie") {
                continue;
            }
            let mode = mode.replace("KEEP", &keep);
            let (reference, driver) = if personality == "gnu" {
                let Some(gnu) = &self.gnu else {
                    continue;
                };
                (gnu, "ld.bfd")
            } else {
                (&self.reference, self.linker.name())
            };
            let a = self.link(&dir, &files, reference, &mode, "ref", &objects)?;
            let b = self.link(&dir, &files, &dir.join(driver), &mode, "bald", &objects)?;
            for diff in compare(&a, &b, personality == "gnu" && mode.contains("-pie")) {
                let mut row = vec![];
                if self.fmt == Format::Elf {
                    row.push(json!(personality));
                }
                row.push(json!(mode));
                row.extend_from_slice(diff.as_array().unwrap());
                found.push(Value::Array(row));
            }
        }
        if found.is_empty() {
            fs::remove_dir_all(dir)?;
        } else {
            eprintln!("preserved at {}", dir.display());
        }
        Ok(found)
    }
}
pub fn campaign(fmt: Format, modes: &'static [(&'static str, &'static str)]) -> Result<ExitCode> {
    let (options, linker) = match fmt {
        Format::Elf => (
            Options::parse(
                &[
                    "x86_64",
                    "aarch64",
                    "riscv64",
                    "riscv32",
                    "i386",
                    "arm",
                    "ppc64le",
                    "ppc64",
                    "s390x",
                    "loongarch64",
                    "sparc64",
                ],
                false,
                &["llvm-mc", "llvm-readelf", "ar"],
            )?,
            Flavor::LdLld,
        ),
        Format::Pe => {
            (Options::parse(&[], false, &["llvm-mc", "llvm-nm", "llvm-readobj", "llvm-ar"])?, Flavor::LldLink)
        }
        Format::Macho => (
            Options::parse(&["arm64", "x86_64"], false, &["llvm-mc", "llvm-nm", "llvm-objdump", "llvm-ar"])?,
            Flavor::Ld64Lld,
        ),
    };
    let reference = reference_lld_path(linker);
    let gnu = match options.arch.as_str() {
        "x86_64" if fmt == Format::Elf => reference_gnu_ld(),
        "aarch64" | "riscv64" => which(&format!("{}-linux-gnu-ld", options.arch)),
        _ => None,
    };
    println!("bald {}, reference {}, first seed {}", options.bald.display(), reference.display(), options.first);
    let campaign = Campaign { options, fmt, linker, reference, gnu, modes };
    let mut failed = 0;
    let mut ran = 0;
    for seed in campaign.options.seeds() {
        ran += 1;
        let found = campaign.case(seed)?;
        if !found.is_empty() {
            failed += 1;
            println!("{seed} {}", serde_json::to_string(&found)?.chars().take(1500).collect::<String>());
        }
    }
    println!("{failed} of {ran} cases disagree");
    Ok(if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

#[cfg(test)]
mod tests {
    use super::{Outcome, Tables, compare, failure};
    fn words(values: &[&str]) -> Outcome {
        Ok(Tables::from([("0".to_owned(), values.iter().map(|s| s.to_string()).collect())]))
    }
    #[test]
    fn compare_length_before_weak_exceptions() {
        let short = words(&["0"]);
        let long = words(&["0", "g0"]);
        assert_eq!(compare(&short, &long, true).len(), 1);
        assert_eq!(compare(&long, &short, true).len(), 1);
        assert!(compare(&short, &words(&["g0"]), true).is_empty());
        assert_eq!(compare(&short, &words(&["g0"]), false).len(), 1);
    }
    #[test]
    fn only_normal_refusals_agree() {
        let refusal = Err(failure(Some(1), "rejected"));
        assert!(compare(&refusal, &Err(failure(Some(1), "different")), false).is_empty());
        for (code, msg) in [(Some(101), ""), (None, ""), (Some(139), ""), (Some(1), "panicked"), (Some(124), "")] {
            let bad = Err(failure(code, msg));
            assert!(!compare(&refusal, &bad, false).is_empty());
            assert!(!compare(&bad, &refusal, false).is_empty());
            assert!(!compare(&bad, &bad, false).is_empty());
        }
    }
}
