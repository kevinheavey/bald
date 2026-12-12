//! Differential SECTIONS layout comparison and symbol-directed reduction.
mod probe_cli;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Rng, checked, run, which};
use bald_test_support_lld::{Flavor, reference_lld_path};
use probe_cli::Options;
use regex_lite::Regex;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

const INPUTS: &[(&str, &str, &str)] = &[
    (".text.a", "ax", "progbits"),
    (".text.b", "ax", "progbits"),
    (".data.x", "aw", "progbits"),
    (".data.y", "aw", "progbits"),
    (".rodata.r", "a", "progbits"),
    (".bss.z", "aw", "nobits"),
    (".foo", "aw", "progbits"),
    (".bar", "a", "progbits"),
];
const OUTPUTS: [&str; 5] = [".text", ".rodata", ".data", ".data2", ".bss"];
fn objects(rng: &mut Rng) -> Vec<String> {
    (0..rng.int(1, 3))
        .map(|o| {
            let mut text = format!(".globl osym{o}\n");
            let count = rng.int(2, INPUTS.len());
            for (name, flags, ty) in rng.sample(INPUTS, count) {
                let p = rng.choice(&[0, 1, 2, 3, 4, 6, 8]);
                let size = rng.int(1, 300);
                let symbol = format!("{}_{o}", name[1..].replace('.', "_"));
                text += &format!(".section {name},\"{flags}\",@{ty}\n.p2align {p}\n.globl {symbol}\n{symbol}:\n");
                if ty == "nobits" {
                    text += &format!(" .zero {size}\n");
                } else {
                    text += &format!(" .fill {size},1,{}\n", rng.int(1, 255));
                }
            }
            text += &format!(".text\nosym{o}: ret\n");
            text
        })
        .collect()
}
struct Generator<'a> {
    rng: &'a mut Rng,
    syms: Vec<String>,
    secs: Vec<&'static str>,
}
impl Generator<'_> {
    fn number(&mut self) -> String {
        let random = self.rng.int(0, 5000).to_string();
        self.rng.choice(&["0", "1", "4", "16", "0x100", "0x1000", "3", &random, "0x40"]).into()
    }
    fn power(&mut self) -> &'static str {
        self.rng.choice(&["1", "2", "4", "8", "16", "32", "0x100", "0x1000"])
    }
    fn expr(&mut self, d: usize) -> String {
        let p = self.rng.random();
        if d > 2 || p < 0.25 {
            let mut terms = vec![self.number(), ".".into(), self.number()];
            terms.extend_from_slice(&self.syms[self.syms.len().saturating_sub(3)..]);
            return self.rng.choice(&terms);
        }
        if p < 0.4 && !self.secs.is_empty() {
            let sec = self.rng.choice(&self.secs);
            return format!("{}({sec})", self.rng.choice(&["ADDR", "SIZEOF", "LOADADDR", "ALIGNOF"]));
        }
        if p < 0.5 {
            return format!("ALIGN({})", self.power());
        }
        if p < 0.55 {
            return format!("ALIGN({}, {})", self.expr(d + 1), self.power());
        }
        if p < 0.65 {
            return format!("{}({}, {})", self.rng.choice(&["MAX", "MIN"]), self.expr(d + 1), self.expr(d + 1));
        }
        if p < 0.7 && !self.syms.is_empty() {
            let i = self.rng.below(self.syms.len() + 1);
            let name = self.syms.get(i).cloned().unwrap_or_else(|| "nosuch".into());
            return format!("DEFINED({name}) ? {} : {}", self.expr(d + 1), self.expr(d + 1));
        }
        if p < 0.75 {
            return "ABSOLUTE(.)".into();
        }
        if p < 0.8 {
            return format!("({})", self.expr(d + 1));
        }
        let op = self.rng.choice(&["+", "-", "*", "&", "|", "<<", ">>", "/", "%"]);
        let first = self.expr(d + 1);
        let second = match op {
            "/" | "%" => self.rng.choice(&["3", "16", "7"]).to_string(),
            "<<" | ">>" => self.rng.choice(&["1", "2", "4"]).to_string(),
            "*" => self.rng.choice(&["2", "3"]).to_string(),
            _ => self.expr(d + 1),
        };
        format!("({first} {op} {second})")
    }
    fn symbol(&mut self) -> String {
        let name = format!("s{}", self.syms.len() + 1);
        let assign = format!("{name} = {}", self.expr(0));
        self.syms.push(name);
        let p = self.rng.random();
        if p < 0.7 {
            format!("{assign};")
        } else if p < 0.85 {
            format!("PROVIDE({assign});")
        } else {
            format!("PROVIDE_HIDDEN({assign});")
        }
    }
    fn dot(&mut self) -> String {
        let choices = [
            format!(". = ALIGN({});", self.power()),
            format!(". += {};", self.rng.choice(&["1", "7", "16", "0x30"])),
            format!(". = . + {};", self.rng.choice(&["2", "9"])),
        ];
        self.rng.choice(&choices)
    }
    fn items(&mut self, pats: &[&str]) -> String {
        let mut parts = vec![];
        for pat in pats {
            let r = self.rng.random();
            if r < 0.15 {
                parts.push(self.symbol());
            } else if r < 0.25 {
                parts.push(self.dot());
            } else if r < 0.3 {
                parts.push(format!("{}({})", self.rng.choice(&["BYTE", "SHORT", "LONG", "QUAD"]), self.rng.below(256)));
            }
            let k = self.rng.random();
            parts.push(if k < 0.15 {
                format!("KEEP(*({pat}))")
            } else if k < 0.25 {
                format!("*(SORT_BY_NAME({pat}))")
            } else if k < 0.3 {
                format!("*(SORT_BY_ALIGNMENT({pat}))")
            } else {
                format!("*({pat})")
            });
        }
        if self.rng.chance(0.3) {
            parts.push(self.symbol());
        }
        parts.join(" ")
    }
    fn script(rng: &mut Rng) -> String {
        let mut g = Generator { rng, syms: vec![], secs: vec![] };
        let mut lines = vec![
            "SECTIONS {".into(),
            format!(
                ". = {};",
                g.rng.choice(&["0x10000", "0x400000", "0x1000 + SIZEOF_HEADERS", "SIZEOF_HEADERS", "0x200000"])
            ),
        ];
        let groups: [&[&str]; 5] =
            [&[".text.a", ".text.b"], &[".rodata.r", ".bar"], &[".data.x"], &[".data.y", ".foo"], &[".bss.z"]];
        // The old seed stream shuffled a temporary slice copy.
        g.rng.shuffle(&mut groups[1..4].to_vec());
        for (name, pats) in OUTPUTS.into_iter().zip(groups) {
            if g.rng.chance(0.3) {
                lines.push(g.symbol());
            }
            if g.rng.chance(0.2) {
                lines.push(g.dot());
            }
            let p = g.rng.random();
            let addr = if p < 0.15 {
                format!(" {}", g.expr(0))
            } else if p < 0.25 {
                format!(" ALIGN({})", g.power())
            } else {
                String::new()
            };
            let mut line = format!("{name}{addr} :");
            if g.rng.chance(0.1) {
                line += &format!(" AT({})", g.expr(0));
            }
            if g.rng.chance(0.1) {
                line += &format!(" ALIGN({})", g.power());
            }
            if g.rng.chance(0.08) {
                line += &format!(" SUBALIGN({})", g.power());
            }
            lines.push(format!("{line} {{ {} }}", g.items(pats)));
            g.secs.push(name);
        }
        if g.rng.chance(0.5) {
            lines.push(g.symbol());
        }
        lines.push("/DISCARD/ : { *(.note.GNU-stack) }".into());
        lines.push("}".into());
        lines.join("\n") + "\n"
    }
}
type Table = BTreeMap<String, Value>;
fn layout(path: &Path) -> Result<(Table, Table)> {
    static SYMBOL: bald_par::Lazy<Regex> = bald_par::Lazy::new(|| Regex::new(r"^(s\d+|\w+_\d+|osym\d+)$").unwrap());
    let data = checked(Command::new("llvm-readelf").arg("-SsW").arg(path), 60, false)?;
    let mut secs = Table::new();
    let mut syms = Table::new();
    for line in String::from_utf8(data.stdout)?.lines() {
        if let Some((_, section)) = line.trim_start().strip_prefix('[').and_then(|s| s.split_once(']')) {
            let f: Vec<_> = section.split_whitespace().collect();
            if f.len() >= 5 && OUTPUTS.contains(&f[0]) {
                secs.insert(f[0].into(), json!([f[2], f[4]]));
            }
        }
        let f: Vec<_> = line.split_whitespace().collect();
        if f.len() >= 8 && f[0].ends_with(':') && SYMBOL.is_match(f[7]) {
            syms.insert(f[7].into(), json!(f[1]));
        }
    }
    Ok((secs, syms))
}
fn changes(a: &Table, b: &Table, limit: usize) -> Table {
    a.keys()
        .chain(b.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter(|key| a.get(*key) != b.get(*key))
        .take(limit)
        .map(|k| (k.clone(), json!([a.get(k), b.get(k)])))
        .collect()
}
fn linkers(driver: &str, dir: &Path) -> Result<[PathBuf; 2]> {
    Ok(if driver == "gnu" {
        let gnu = env::var_os("BALD_REFERENCE_GNU_LD")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(|| which("ld"))
            .context("missing GNU ld")?;
        [std::path::absolute(gnu)?, dir.join("ld.bfd")]
    } else {
        [reference_lld_path(Flavor::LdLld), dir.join("ld.lld")]
    })
}
fn link(dir: &Path, linker: &Path, inputs: &[String], out: &str, bald: bool) -> Result<(i32, String)> {
    let mut cmd = Command::new(linker);
    cmd.current_dir(dir);
    if bald {
        cmd.arg("--no-fork").env("BALD_CACHE", "0");
    }
    let script = if out == "red.out" { "red.ld" } else { "t.ld" };
    let result = run(cmd.args(["-T", script, "-e", "0"]).args(inputs).args(["-o", out]), 60);
    match result {
        Ok(output) => Ok((output.status.code().unwrap_or(-1), String::from_utf8_lossy(&output.stderr).into_owned())),
        Err(e) if format!("{e:#}").contains("timed out") => Ok((137, "timeout".into())),
        Err(e) => Err(e),
    }
}
fn case(args: &Options, seed: u64) -> Result<Vec<Value>> {
    let mut rng = Rng::new(seed);
    let dir = args.case(&format!("c{seed}"), &["ld.bfd", "ld.lld"])?;
    let mut inputs = vec![];
    for (i, obj) in objects(&mut rng).iter().enumerate() {
        let src = format!("o{i}.s");
        let out = format!("o{i}.o");
        fs::write(dir.join(&src), obj)?;
        checked(
            Command::new("llvm-mc").current_dir(&dir).args(["-filetype=obj", "-triple=x86_64", &src, "-o", &out]),
            30,
            false,
        )?;
        inputs.push(out);
    }
    fs::write(dir.join("t.ld"), Generator::script(&mut rng))?;
    let mut found = vec![];
    for driver in &args.drivers {
        let [reference, bald] = linkers(driver, &dir)?;
        let (a, left) = link(&dir, &reference, &inputs, "r.out", false)?;
        let (b, right) = link(&dir, &bald, &inputs, "b.out", true)?;
        if !(0..128).contains(&b) || b == 101 || right.contains("internal error") || right.contains("panicked") {
            found.push(json!([driver, "crash", b, right.chars().take(300).collect::<String>()]));
        } else if (a == 0) != (b == 0) {
            found.push(json!([
                driver,
                "rc",
                a,
                b,
                left.chars().take(200).collect::<String>(),
                right.chars().take(200).collect::<String>()
            ]));
        } else if a == 0 {
            // The reference can exit 0 yet write no readable ELF (LLD 23 lets
            // a section placed at address 0 overwrite its headers): record it
            // rather than abort the campaign.
            let (sa, ya) = match layout(&dir.join("r.out")) {
                Ok(tables) => tables,
                Err(error) => {
                    found.push(json!([
                        driver,
                        "reference-unreadable",
                        format!("{error:#}").chars().take(200).collect::<String>()
                    ]));
                    continue;
                }
            };
            let (sb, yb) = layout(&dir.join("b.out"))?;
            if sa != sb || ya != yb {
                found.push(json!([driver, "layout", changes(&sa, &sb, usize::MAX), changes(&ya, &yb, 6)]));
            }
        }
    }
    if found.is_empty() {
        fs::remove_dir_all(dir)?;
    } else {
        eprintln!("preserved at {}", dir.display());
    }
    Ok(found)
}

fn reduce(args: &Options, dir: &Path) -> Result<()> {
    let dir = dir.canonicalize()?;
    let symbol = args.symbol.as_deref().context("--reduce requires --symbol")?;
    args.drivers(&dir, &["ld.bfd", "ld.lld"])?;
    let [reference, bald] = linkers(&args.drivers[0], &dir)?;
    let mut inputs = fs::read_dir(&dir)?
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter(|s| s.starts_with('o') && s.ends_with(".o"))
        .collect::<Vec<_>>();
    inputs.sort();
    let outcome = |linker: &Path, candidate: bool| -> Result<Result<Vec<String>, String>> {
        let (code, stderr) = link(&dir, linker, &inputs, "red.out", candidate)?;
        if code != 0 {
            return Ok(Err(stderr));
        }
        let nm = checked(Command::new("nm").arg(dir.join("red.out")), 60, false)?;
        Ok(Ok(String::from_utf8(nm.stdout)?
            .lines()
            .filter(|l| l.ends_with(&format!(" {symbol}")))
            .filter_map(|l| l.split_whitespace().next().map(str::to_owned))
            .collect()))
    };
    let disagrees = |lines: &[String]| -> Result<bool> {
        fs::write(dir.join("red.ld"), lines.join("\n") + "\n")?;
        let a = outcome(&reference, false)?;
        let b = outcome(&bald, true)?;
        Ok(if symbol == "rc" {
            a.is_ok() && b.is_err()
        } else {
            matches!((a,b),(Ok(x),Ok(y)) if !x.is_empty()&&!y.is_empty()&&x!=y)
        })
    };
    let mut lines: Vec<String> = fs::read_to_string(dir.join("t.ld"))?.trim().lines().map(str::to_owned).collect();
    ensure!(disagrees(&lines)?, "the case does not disagree on that symbol");
    let body = Regex::new(r"^(.*\{ )(.*)( \}.*)$")?;
    let tokens = Regex::new(r"[^;]+;|\S+\([^)]*\)\)?|\S+")?;
    'outer: loop {
        for i in 1..lines.len().saturating_sub(1) {
            let mut trial = lines.clone();
            trial.remove(i);
            if disagrees(&trial)? {
                lines = trial;
                continue 'outer;
            }
        }
        for (i, line) in lines.iter().enumerate() {
            let Some(parts) = body.captures(line) else { continue };
            let items = tokens.find_iter(&parts[2]).map(|m| m.as_str()).collect::<Vec<_>>();
            for j in 0..items.len() {
                let mut kept = items.clone();
                kept.remove(j);
                let mut trial = lines.clone();
                trial[i] = format!("{}{}{}", &parts[1], kept.join(" "), &parts[3]);
                if disagrees(&trial)? {
                    lines = trial;
                    continue 'outer;
                }
            }
        }
        break;
    }
    let script = lines.join("\n") + "\n";
    fs::write(dir.join("red.ld"), &script)?;
    println!("{script}\nreference {:?}\nbald {:?}", outcome(&reference, false)?, outcome(&bald, true)?);
    Ok(())
}
fn main() -> Result<ExitCode> {
    let args = Options::parse(&[], true, &["llvm-mc", "llvm-readelf", "nm"])?;
    if let Some(dir) = &args.reduce {
        reduce(&args, dir)?;
        return Ok(ExitCode::SUCCESS);
    }
    println!("bald {}, first seed {}", args.bald.display(), args.first);
    let mut failed = 0;
    let mut crashed = 0;
    let mut ran = 0;
    for seed in args.seeds() {
        ran += 1;
        let found = case(&args, seed)?;
        if !found.is_empty() {
            failed += 1;
            crashed += usize::from(found.iter().any(|item| item[1] == "crash"));
            println!("{seed} {}", serde_json::to_string(&found)?.chars().take(1200).collect::<String>());
        }
    }
    println!("{failed} of {ran} cases disagree, {crashed} crash bald");
    Ok(if crashed > 0 || args.strict && failed > 0 { ExitCode::FAILURE } else { ExitCode::SUCCESS })
}
#[test]
fn scripts_match_recorded_python_seeds() {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    for seed in 0..30 {
        let mut rng = Rng::new(seed);
        for src in objects(&mut rng) {
            hash.update(src);
        }
        hash.update(Generator::script(&mut rng));
    }
    assert_eq!(probe_cli::hex(&hash.finalize()), "dd18419b6faceb2c30dce594fc759a4ff6aad734278254ad38eaa50bdfbc3466");
}
