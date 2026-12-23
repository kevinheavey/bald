//! Incremental Lua links against uncached scratch links after edits to weakly reached definitions.
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Rng, checked, root, run, symlink, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use regex_lite::Regex;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

const PROBES: usize = 24;
const HELP: &str = "fuzz-incremental-lua [seconds] [seed] [--seed N] [--steps N] [--bald PATH]
  [--cflags '-O2 -fPIE'] [--ldflags '-pie -Wl,--incremental'] [--driver ld.bfd|ld.lld]
  [--cross aarch64|riscv64|s390x] [--lua-src DIR] [--work DIR]
Lua 5.4 sources default to the lua-src crate in the Cargo registry.
Default 50 steps, or run until the time budget expires.";

#[derive(Debug)]
struct Options {
    budget: f64,
    seed: u64,
    steps: usize,
    bald: Option<PathBuf>,
    src: Option<PathBuf>,
    work: PathBuf,
    driver: String,
    cross: Option<String>,
    cflags: Vec<String>,
    ldflags: Vec<String>,
}

impl Options {
    fn parse(args: impl IntoIterator<Item = String>) -> Result<Self> {
        let mut result = Self {
            budget: 0.0,
            seed: u64::from(SystemTime::now().duration_since(UNIX_EPOCH)?.subsec_nanos()) % (1 << 20),
            steps: 50,
            bald: None,
            src: None,
            work: std::env::temp_dir().join("bald-fuzz-incremental-lua"),
            driver: "ld.bfd".into(),
            cross: None,
            cflags: vec!["-O2".into(), "-fPIE".into()],
            ldflags: vec!["-pie".into(), "-Wl,--incremental".into()],
        };
        let mut args = args.into_iter();
        let mut positionals = Vec::new();
        let mut steps = None;
        while let Some(arg) = args.next() {
            if arg == "-h" || arg == "--help" {
                println!("{HELP}");
                std::process::exit(0);
            }
            if !arg.starts_with("--") {
                positionals.push(arg);
                continue;
            }
            let (key, value) = match arg.split_once('=') {
                Some((k, v)) => (k, v.to_owned()),
                None => (arg.as_str(), args.next().with_context(|| format!("{arg} requires a value"))?),
            };
            match key {
                "--seed" => result.seed = value.parse()?,
                "--steps" => steps = Some(value.parse()?),
                "--bald" => result.bald = Some(value.into()),
                "--lua-src" => result.src = Some(value.into()),
                "--work" => result.work = value.into(),
                "--cross" if matches!(value.as_str(), "aarch64" | "riscv64" | "s390x") => result.cross = Some(value),
                "--driver" if matches!(value.as_str(), "ld.bfd" | "ld.lld") => result.driver = value,
                "--cflags" => result.cflags = shlex::split(&value).context("invalid --cflags quoting")?,
                "--ldflags" => result.ldflags = shlex::split(&value).context("invalid --ldflags quoting")?,
                _ => bail!("unknown option or invalid value: {key} {value}\n{HELP}"),
            }
        }
        ensure!(positionals.len() <= 2, "{HELP}");
        if let Some(seconds) = positionals.first() {
            result.budget = seconds.parse()?;
        }
        if let Some(seed) = positionals.get(1) {
            result.seed = seed.parse()?;
        }
        ensure!(result.budget >= 0.0 && result.budget.is_finite(), "seconds must be finite and nonnegative");
        result.steps = steps.unwrap_or(if result.budget > 0.0 { usize::MAX } else { 50 });
        Ok(result)
    }
    fn compiler(&self) -> String {
        self.cross.as_ref().map_or_else(|| "gcc".into(), |arch| format!("{arch}-linux-gnu-gcc"))
    }
}

fn subdirs(parent: &Path, prefix: &'static str) -> impl Iterator<Item = PathBuf> + use<> {
    parent
        .read_dir()
        .into_iter()
        .flatten()
        .flatten()
        .filter(move |e| e.file_name().to_string_lossy().starts_with(prefix))
        .map(|e| e.path())
        .filter(|p| p.is_dir())
}

fn find_lua() -> Option<PathBuf> {
    let cargo = std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|p| PathBuf::from(p).join(".cargo")))?;
    subdirs(&cargo.join("registry/src"), "")
        .flat_map(|dir| subdirs(&dir, "lua-src-"))
        .flat_map(|dir| subdirs(&dir, "lua-5.4"))
        .max()
}

fn host_source() -> String {
    let mut source =
        String::from("#include \"lua.h\"\n#include \"lualib.h\"\n#include \"lauxlib.h\"\n#include <stdio.h>\n");
    for k in 0..PROBES {
        source += &format!(
            "extern long probe_{k}(long) __attribute__((weak)); extern long pdata_{k}[] __attribute__((weak));\n"
        );
    }
    source += r#"int main(int argc, char **argv) { lua_State *L = luaL_newstate(); luaL_openlibs(L);
 if (luaL_dofile(L, argv[1])) { printf("ERR %s\n", lua_tostring(L, -1)); return 1; } lua_close(L);
"#;
    for k in 0..PROBES {
        source += &format!(
            " if (probe_{k}) printf(\"p{k}=%ld\\n\", probe_{k}({k})); if (pdata_{k}) printf(\"d{k}=%ld\\n\", pdata_{k}[0] + pdata_{k}[1]);\n"
        );
    }
    source + " return 0; }\n"
}

fn body(rng: &mut Rng, max: usize) -> String {
    (0..rng.int(1, max))
        .map(|_| format!("x = x * {} + {};", rng.int(2, 9), rng.int(0, 99)))
        .collect::<Vec<_>>()
        .join(" ")
}

fn block(rng: &mut Rng, k: usize, kind: &str) -> String {
    let v = rng.int(1, 1000);
    match kind {
        "func" => format!("long probe_{k}(long x){{ {} return (x & 0xffff) + {v}; }}", body(rng, 30)),
        "funcdata" => {
            let len = rng.int(1, 2000);
            format!(
                "static const char ps{k}[] = \"{}\"; static long helper{k}(long x){{ {} return x; }} long probe_{k}(long x){{ return (helper{k}(x) & 0xff) + sizeof(ps{k}) + ps{k}[{}] + {v}; }}",
                "y".repeat(len),
                body(rng, 10),
                len / 2
            )
        }
        "calls" => format!(
            "#include \"lstring.h\"\n#include \"lobject.h\"\nlong probe_{k}(long x){{ return luaO_ceillog2((unsigned)x * {v} + 1) + {v}; }}"
        ),
        "data" => {
            let tail = (0..rng.int(0, 50)).map(|_| rng.int(0, 9).to_string()).collect::<Vec<_>>().join(", ");
            format!("long pdata_{k}[] = {{ {v}, {}, {tail} }};", rng.int(0, 99))
        }
        "ptrdata" => {
            format!("static long pd{k}a = {v}; long *pp{k} = &pd{k}a; long probe_{k}(long x){{ return *pp{k} + x; }}")
        }
        "tls" => format!("static __thread long pt{k} = {v}; long probe_{k}(long x){{ return pt{k} + x; }}"),
        "bss" => format!(
            "static long pz{k}[{}]; long probe_{k}(long x){{ pz{k}[0] += x; return pz{k}[0] + {v}; }}",
            rng.int(1, 3000)
        ),
        _ => unreachable!(),
    }
}

struct Edits {
    rng: Rng,
    owners: BTreeMap<usize, (usize, &'static str)>,
    blocks: Vec<Vec<(usize, String)>>,
    tweak: Regex,
}

impl Edits {
    fn new(seed: u64, count: usize) -> Self {
        Self {
            rng: Rng::new(seed),
            owners: BTreeMap::new(),
            blocks: vec![Vec::new(); count],
            tweak: Regex::new(r"\+ ([0-9]+); \}$|\{ ([0-9]+),").unwrap(),
        }
    }
    fn next(&mut self) -> Option<(usize, String)> {
        let rng = &mut self.rng;
        let op = rng.random();
        if !self.owners.is_empty() && op < 0.7 {
            let k = *self.owners.keys().nth(rng.below(self.owners.len()))?;
            let (idx, kind) = self.owners[&k];
            let edits = &mut self.blocks[idx];
            if op < 0.2 {
                self.owners.remove(&k);
                edits.retain(|(n, _)| *n != k);
                return Some((idx, format!("remove {k}")));
            }
            let (_, text) = edits.iter_mut().find(|(n, _)| *n == k)?;
            if op < 0.55 {
                if let Some(caps) = self.tweak.captures(text) {
                    let digits = caps.get(1).or_else(|| caps.get(2)).unwrap().range();
                    text.replace_range(digits, &rng.int(1, 1000).to_string());
                }
                return Some((idx, format!("tweak {k}")));
            }
            *text = block(rng, k, kind);
            return Some((idx, format!("regenerate {k} {kind}")));
        }
        let free: Vec<_> = (0..PROBES).filter(|k| !self.owners.contains_key(k)).collect();
        if free.is_empty() {
            return None;
        }
        let k = rng.choice(&free);
        let idx = rng.below(self.blocks.len());
        let kind = rng.choice(&["func", "func", "funcdata", "calls", "data", "ptrdata", "tls", "bss"]);
        self.blocks[idx].push((k, block(rng, k, kind)));
        self.owners.insert(k, (idx, kind));
        Some((idx, format!("add {k} {kind}")))
    }
}

struct Session {
    options: Options,
    src: PathBuf,
    dir: PathBuf,
    files: Vec<String>,
    original: Vec<String>,
    edits: Edits,
}

impl Session {
    fn compile(&self, index: Option<usize>) -> Result<()> {
        let mut cmd = Command::new(self.options.compiler());
        cmd.current_dir(&self.dir).args(&self.options.cflags);
        let name = if let Some(i) = index {
            let name = &self.files[i];
            let mut source = self.original[i].clone();
            source.push('\n');
            source += &self.edits.blocks[i].iter().map(|(_, s)| s.as_str()).collect::<Vec<_>>().join("\n");
            fs::write(self.dir.join(name), source)?;
            cmd.arg("-DLUA_USE_LINUX");
            name.as_str()
        } else {
            "host.c"
        };
        checked(
            cmd.arg("-I").arg(&self.src).args(["-c", name, "-o"]).arg(Path::new(name).with_extension("o")),
            90,
            false,
        )?;
        Ok(())
    }

    fn link(&self, cache: bool) -> Result<Output> {
        let mut cmd = Command::new(self.options.compiler());
        cmd.current_dir(&self.dir)
            .arg("-B")
            .arg(&self.dir)
            .arg(if self.options.driver == "ld.lld" { "-fuse-ld=lld" } else { "-fuse-ld=bfd" })
            .args(&self.options.ldflags);
        if cache {
            cmd.arg("-Wl,--stats");
        } else {
            cmd.env("BALD_CACHE", "0");
        }
        cmd.args(self.files.iter().map(|name| Path::new(name).with_extension("o"))).args([
            "host.o",
            "-lm",
            "-ldl",
            "-o",
            if cache { "inc" } else { "cold" },
        ]);
        checked(&mut cmd, 90, false)
    }

    fn execute(&self, name: &str) -> Result<Workload> {
        let path = self.dir.join(name);
        let mut cmd = if let Some(arch) = &self.options.cross {
            let mut cmd = Command::new(format!("qemu-{arch}-static"));
            cmd.arg("-L").arg(format!("/usr/{arch}-linux-gnu")).arg(path);
            cmd
        } else {
            Command::new(path)
        };
        let result = run(cmd.current_dir(&self.dir).arg("test.lua"), 60)?;
        Ok(Workload { code: result.status.code(), stdout: result.stdout, stderr: result.stderr })
    }

    fn exercise(&mut self, start: Instant) -> Result<()> {
        for i in 0..self.files.len() {
            self.compile(Some(i))?;
        }
        self.compile(None)?;
        self.link(true)?;
        let mut replaced = false;
        for step in 0..self.options.steps {
            if self.options.budget > 0.0 && start.elapsed().as_secs_f64() >= self.options.budget {
                break;
            }
            let Some((idx, what)) = self.edits.next() else {
                continue;
            };
            let name = &self.files[idx];
            self.compile(Some(idx))?;
            let inc = self.link(true).with_context(|| format!("step {step} {name} {what} incremental"))?;
            self.link(false).with_context(|| format!("step {step} {name} {what} scratch"))?;
            let stderr = String::from_utf8_lossy(&inc.stderr);
            let strategy = stderr
                .lines()
                .filter(|s| {
                    ["re-place", "replace-link", "patch-link", "null-link", "declined"]
                        .iter()
                        .any(|word| s.contains(word))
                })
                .map(|s| s.chars().skip(6).take(84).collect::<String>())
                .collect::<Vec<_>>()
                .join("; ");
            println!("{step} {name} {what} | {}", strategy.chars().take(200).collect::<String>());
            compare_step(&self.dir, step, &stderr, &mut replaced, |name| self.execute(name))?;
        }
        Ok(())
    }
}

fn main() -> Result<()> {
    let options = Options::parse(std::env::args().skip(1))?;
    for tool in
        std::iter::once(options.compiler()).chain(options.cross.iter().map(|arch| format!("qemu-{arch}-static")))
    {
        if which(&tool).is_none() {
            nothing_checked(format!("{tool} not found"));
        }
    }
    let Some(src) = options.src.clone().or_else(find_lua) else {
        nothing_checked("no Lua 5.4 source (pass --lua-src DIR or cargo fetch lua-src)");
    };
    let src = src.canonicalize()?;
    let start = Instant::now();
    let bald = options
        .bald
        .clone()
        .or_else(|| {
            ["ci-test", "release", "debug"]
                .iter()
                .map(|profile| root().join("target").join(profile).join("bald"))
                .find(|p| p.is_file())
        })
        .context("build bald or pass --bald")?
        .canonicalize()?;
    let mut files: Vec<_> = fs::read_dir(&src)?
        .map(|e| e.map(|x| x.file_name().to_string_lossy().into_owned()))
        .collect::<std::io::Result<_>>()?;
    files.retain(|f| f.ends_with(".c") && !matches!(f.as_str(), "lua.c" | "luac.c"));
    files.sort();
    ensure!(files.iter().any(|f| f == "lapi.c"), "expected a Lua source directory containing lapi.c");
    let original = files.iter().map(|name| fs::read_to_string(src.join(name))).collect::<std::io::Result<_>>()?;
    let edits = Edits::new(options.seed, files.len());
    fs::create_dir_all(&options.work)?;
    let prefix = format!("{}-{}-", options.cross.as_deref().unwrap_or("native"), options.seed);
    // Each run gets its own workspace, leaving prior failures replayable.
    let dir = tempfile::Builder::new().prefix(&prefix).tempdir_in(options.work.canonicalize()?)?.keep();
    println!("seed {} Lua {} work {}", options.seed, src.display(), dir.display());
    symlink(&bald, &dir.join(&options.driver))?;
    fs::write(dir.join("host.c"), host_source())?;
    fs::write(dir.join("test.lua"), include_str!("test.lua"))?;
    let mut session = Session { options, src, dir, files, original, edits };
    session.exercise(start)?;
    println!("ok {}", session.options.seed);
    fs::remove_dir_all(session.dir)?;
    Ok(())
}

#[test]
fn original_edit_schedule() {
    let mut edits = Edits::new(77, 2);
    for (i, op) in [
        (0, "add 10 calls"),
        (1, "add 3 bss"),
        (0, "add 8 func"),
        (1, "add 20 func"),
        (0, "add 5 func"),
        (0, "tweak 5"),
        (0, "add 7 funcdata"),
    ] {
        assert_eq!(edits.next(), Some((i, op.into())));
    }
}
#[test]
fn positional_seed_precedes_option_and_quoted_flags_survive() {
    let args = Options::parse(["--seed=4", "1", "8", "--cflags", "-O2 '-Ispace here'"].map(String::from)).unwrap();
    assert_eq!(args.seed, 8);
    assert_eq!(args.cflags, ["-O2", "-Ispace here"]);
    assert!(Options::parse(["--cross=unsupported".to_owned()]).is_err());
}

#[derive(Debug)]
struct Workload {
    code: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

// Always execute both images, even when their layouts cannot be compared.
fn compare_step(
    dir: &Path,
    step: usize,
    stderr: &str,
    replaced: &mut bool,
    mut execute: impl FnMut(&str) -> Result<Workload>,
) -> Result<()> {
    let inc = execute("inc")?;
    let cold = execute("cold")?;
    ensure!(
        inc.code == Some(0) && cold.code == Some(0),
        "step {step} programs failed: incremental {:?} {}, scratch {:?} {}",
        inc.code,
        String::from_utf8_lossy(&inc.stderr),
        cold.code,
        String::from_utf8_lossy(&cold.stderr)
    );
    ensure!(
        inc.stdout == cold.stdout,
        "step {step} programs differ: incremental {}, scratch {}",
        String::from_utf8_lossy(&inc.stdout),
        String::from_utf8_lossy(&cold.stdout)
    );
    let null = stderr.contains("bald: null-link");
    let patch = stderr.contains("bald: patch-link") && !null;
    *replaced = stderr.contains("bald: replace-link") || (patch || null) && *replaced;
    if patch && !*replaced {
        ensure!(
            fs::read(dir.join("inc"))? == fs::read(dir.join("cold"))?,
            "step {step}: patch-link output not byte-identical to scratch"
        );
    }
    Ok(())
}

#[cfg(test)]
mod oracle_tests;
