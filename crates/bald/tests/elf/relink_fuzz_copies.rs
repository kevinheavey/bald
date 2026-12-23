#![cfg(not(windows))]

//! Relinks of random C++ programs whose objects share inline functions,
//! classes and variables: each edit's link is compared with a link of the
//! same objects from scratch. The copies differ from object to object, as
//! the language forbids and a stale object or another option makes them, so
//! that the program prints whose copy the link kept. It also looks at the
//! code of functions through pointers to them, which is not to be a jump.
//!
//! `BALD_RELINK_FUZZ_STEPS`, `_SEED`, `_SEEDS`, `_SECONDS` and `_KEEP` are
//! those of `scripts/README.md`'s relink fuzzing.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::fs::make_file_link;
use bald_test_support_incremental::loader_view::loads_like;
use bald_test_support_relink::exec::{available, checked, output};
use bald_test_support_relink_rng::Rng;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// The shared definitions a program has, of the kinds [`Unit::shared`] tells.
const SHARED: usize = 22;

#[derive(Clone, Debug)]
struct Unit {
    /// The shared definitions it has a copy of, each with the copy's
    /// variant: a constant, and how much code or data it is.
    uses: BTreeMap<usize, u32>,
    base: u32,
    /// Statements of its own function, and functions of its own.
    ops: usize,
    more: usize,
    data: usize,
    flags: usize,
    /// The units whose main functions it points to.
    points: BTreeSet<usize>,
    /// Uses of shared definitions, by variant, in a function nothing calls.
    idle: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Pie,
    /// At a fixed address, with shared libraries.
    Fixed,
    Static,
    Shared,
}

#[derive(Clone, Debug)]
struct Config {
    prefix: &'static str,
    qemu: Option<(&'static str, &'static str)>,
    shape: Shape,
    lld: bool,
    collects: bool,
    debug: bool,
    /// How many of the last units are members of an archive.
    archived: usize,
    levels: &'static [&'static str],
}

impl Unit {
    fn random(rng: &mut Rng) -> Self {
        let uses = (0..rng.range(1, 7)).map(|_| (rng.below(SHARED), rng.range(0, 6))).collect();
        let (ops, more, data) = (rng.below(5), rng.below(3), rng.below(3));
        let points = (0..rng.below(3)).map(|_| rng.below(4)).collect();
        Unit { uses, base: rng.range(1, 90), ops, more, data, flags: rng.below(4), points, idle: rng.range(3, 8) }
    }

    /// Its copy of the definition `n`: statements that call it, on `a`.
    fn shared(n: usize, variant: u32, text: &mut String) -> String {
        let value = variant * 7 + n as u32;
        let padding = |what: &str| what.repeat(variant as usize * 2);
        let grown = padding("  x = x * 3u + (x >> 5);\n");
        let quiet = "__attribute__((noinline))";
        match n % 11 {
            0 => {
                let _ =
                    write!(text, "inline {quiet} unsigned s{n}(unsigned x) {{\n{grown}  return x + {value}u;\n}}\n");
                format!("a += s{n}(a);")
            }
            // One that calls another only it names.
            1 => {
                let _ = write!(
                    text,
                    "inline {quiet} unsigned t{n}(unsigned x) {{ return x ^ {value}u; }}\n\
                     inline {quiet} unsigned s{n}(unsigned x) {{\n{grown}  return t{n}(x) + 1u;\n}}\n"
                );
                format!("a += s{n}(a);")
            }
            // A class with a vtable, a constructor's and a destructor's names.
            2 => {
                let _ = write!(
                    text,
                    "struct S{n} {{ unsigned v; {quiet} S{n}(unsigned v) : v(v + {value}u) {{ fuzz_sink += v; }}\n\
                     \x20 {quiet} virtual ~S{n}() {{ fuzz_sink = fuzz_sink * 3u + {value}u; }}\n\
                     \x20 virtual unsigned get(unsigned x) {{\n{grown}  return x + v;\n  }} }};\n\
                     inline {quiet} unsigned s{n}(S{n} *p, unsigned x) {{ return p->get(x); }}\n"
                );
                format!("{{ S{n} o(a); a += s{n}(&o, a); }}")
            }
            // A variable, which a larger copy moves.
            3 => {
                let words: Vec<_> = (0..=variant % 3).map(|i| format!("{}u", value + i)).collect();
                let _ = writeln!(text, "inline volatile unsigned s{n}[] = {{ {} }};", words.join(", "));
                format!("a += s{n}[0]++;")
            }
            4 => {
                let _ = write!(
                    text,
                    "inline {quiet} unsigned s{n}(unsigned x) {{\n  static unsigned count = fuzz_sink + {value}u;\n\
                     \x20 static unsigned zero;\n{grown}  count += x; zero += {value}u;\n  return count ^ zero;\n}}\n"
                );
                format!("a += s{n}(a);")
            }
            5 => {
                let _ = write!(
                    text,
                    "struct E{n} {{ unsigned v; }};\n\
                     inline {quiet} void t{n}(unsigned x) {{ if (x & 1u) throw E{n}{{x + {value}u}}; fuzz_sink += x; }}\n\
                     inline {quiet} unsigned s{n}(unsigned x) {{\n{grown}\
                     \x20 try {{ t{n}(x); }} catch (const E{n} &e) {{ return e.v; }}\n  return {value}u;\n}}\n"
                );
                format!("a += s{n}(a);")
            }
            6 => {
                let _ = writeln!(
                    text,
                    "inline {quiet} const char *s{n}(unsigned x) {{ return x & 1u ? \"odd {value}\" : \"even{n}\"; }}"
                );
                format!("a = a * 31u + (unsigned char)s{n}(a)[a % 5u] + (unsigned char)s{n}(1u)[4];")
            }
            // Its address, which every object has to agree on.
            7 => {
                let _ =
                    write!(text, "inline {quiet} unsigned s{n}(unsigned x) {{\n{grown}  return x - {value}u;\n}}\n");
                format!("fuzz_same({n}, s{n}); a += fuzz_through({n}, a);")
            }
            // A template's two instances.
            8 => {
                let _ = write!(
                    text,
                    "template<int N> struct T{n} {{ unsigned v[N]; T{n}() {{ for (unsigned &x : v) x = {value}u; }}\n\
                     \x20 {quiet} unsigned sum(unsigned x) const {{\n{grown}    for (unsigned y : v) x += y;\n    return x;\n  }} }};\n"
                );
                format!("a += T{n}<2>().sum(a) + T{n}<{}>().sum(a);", variant % 2 + 3)
            }
            9 => {
                let _ = write!(
                    text,
                    "__attribute__((weak)) {quiet} unsigned s{n}(unsigned x) {{\n{grown}  return x * 5u + {value}u;\n}}\n"
                );
                format!("a += s{n}(a);")
            }
            _ => {
                let _ = write!(
                    text,
                    "__attribute__((visibility(\"hidden\"))) inline {quiet} unsigned s{n}(unsigned x) {{\n{grown}\
                     \x20 return x + {value}u;\n}}\n"
                );
                format!("a += s{n}(a);")
            }
        }
    }

    fn source(&self, id: usize) -> String {
        let mut text = String::from(
            "extern volatile unsigned fuzz_sink;\nvoid fuzz_same(int, unsigned (*)(unsigned));\n\
             unsigned fuzz_through(int, unsigned);\n",
        );
        let mut calls: Vec<(u32, String)> =
            self.uses.iter().map(|(&n, &variant)| (variant, Self::shared(n, variant, &mut text))).collect();
        let Unit { base, ops, more, data, .. } = *self;
        for i in 0..data {
            let _ = writeln!(text, "unsigned d{id}_{i}[{}] = {{ {base}u }};", i + ops + 1);
        }
        for i in 0..more {
            let _ = writeln!(
                text,
                "__attribute__((noinline)) unsigned g{id}_{i}(unsigned x) {{ return x * {}u + {base}u; }}",
                i + 2
            );
        }
        self.points.iter().for_each(|to| text += &format!("unsigned u{to}(unsigned);\n"));
        let idle: Vec<_> = calls.extract_if(.., |(variant, _)| *variant >= self.idle).collect();
        let _ = writeln!(text, "unsigned q{id}(unsigned a) {{");
        idle.iter().for_each(|(_, call)| text += &format!("  {call}\n"));
        text += "  return a;\n}\n";
        let _ = writeln!(text, "unsigned u{id}(unsigned a) {{\n  a = a * 31u + {base}u;");
        for to in &self.points {
            let _ = writeln!(text, "  fuzz_same({}, u{to});", SHARED + to);
        }
        for (_, call) in calls {
            let _ = writeln!(text, "  {call}");
        }
        for i in 0..ops {
            let _ = writeln!(text, "  a ^= (a << {}) + fuzz_sink * {}u;", i + 1, base + i as u32);
        }
        (0..more).for_each(|i| text += &format!("  a += g{id}_{i}(a);\n"));
        (0..data).for_each(|i| text += &format!("  a += d{id}_{i}[0]++;\n"));
        text + "  return a;\n}\n"
    }
}

/// Whether a function starts with a jump, as compiled code may as well: a
/// link from scratch says which.
const JUMPS: &str = "static unsigned jump(const unsigned char *code) {\n\
    #if defined __x86_64__\n  if (code[0] == 0xf3 && code[1] == 0x0f) code += 4;\n  return code[0] == 0xe9;\n\
    #elif defined __aarch64__\n  unsigned word = *(const unsigned *)code;\n\
    \x20 return word >> 26 == 5 || (word & 0x9f00001fu) == 0x90000010u;\n\
    #else\n  return (code[0] & 0x7f) == 0x17 || (code[0] & 0xff) == 0x6f;\n#endif\n}\n";

fn hub(units: usize) -> String {
    let mut text = format!(
        "volatile unsigned fuzz_sink = 1;\nstatic unsigned (*kept[{}])(unsigned);\nstatic unsigned differ, jumps;\n\
         extern \"C\" int printf(const char *, ...);\n{JUMPS}\
         void fuzz_same(int n, unsigned (*f)(unsigned)) {{\n  if (kept[n] && kept[n] != f) ++differ;\n\
         \x20 kept[n] = f; jumps = jumps * 3u + jump((const unsigned char *)f);\n}}\n\
         unsigned fuzz_through(int n, unsigned a) {{ return kept[n](a); }}\n",
        SHARED + units
    );
    (0..units).for_each(|i| text += &format!("unsigned u{i}(unsigned);\n"));
    text += "unsigned fuzz_check() {\n  unsigned h = 7;\n";
    (0..units).for_each(|i| text += &format!("  h = h * 31u + u{i}(h); printf(\"{i} %x %x\\n\", h, fuzz_sink);\n"));
    text + "  printf(\"%u %x\\n\", differ, jumps);\n  return h;\n}\n"
}

const MAIN: &str = "unsigned fuzz_check();\nint main() { return fuzz_check() == 0x12345678u; }\n";

struct Session {
    dir: tempfile::TempDir,
    config: Config,
    units: Vec<Unit>,
    written: BTreeMap<String, String>,
}

impl Session {
    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    /// Compile `name.cc` unless it is as it was.
    fn compile(&mut self, name: &str, text: String, level: &str) -> Result<(), String> {
        let stamp = format!("{level}\n{text}");
        if self.written.get(name) == Some(&stamp) {
            return Ok(());
        }
        std::fs::write(self.path(&format!("{name}.cc")), text).map_err(|e| e.to_string())?;
        let mut command = Command::new(format!("{}g++", self.config.prefix));
        command.args(["-std=c++17", "-w", level, "-c"]).arg(match self.config.shape {
            Shape::Pie => "-fPIE",
            Shape::Static | Shape::Fixed => "-fno-pic",
            Shape::Shared => "-fPIC",
        });
        command.args(self.config.debug.then_some("-g"));
        command.args(self.config.collects.then_some("-ffunction-sections"));
        command.arg(self.path(&format!("{name}.cc"))).arg("-o").arg(self.path(&format!("{name}.o")));
        checked(&mut command, 120)?;
        self.written.insert(name.to_owned(), stamp);
        Ok(())
    }

    fn build(&mut self) -> Result<(), String> {
        self.compile("hub", hub(self.units.len()), "-O1")?;
        self.compile("main", MAIN.into(), "-O1")?;
        for (id, unit) in self.units.clone().iter().enumerate() {
            let level = self.config.levels[unit.flags % self.config.levels.len()];
            self.compile(&format!("u{id}"), unit.source(id), level)?;
        }
        if self.config.archived > 0 {
            let archive = self.path("libu.a");
            let _ = std::fs::remove_file(&archive);
            let members = (self.units.len() - self.config.archived..self.units.len()).map(|i| format!("u{i}.o"));
            checked(Command::new("ar").current_dir(self.dir.path()).args(["rcs", "libu.a"]).args(members), 60)?;
        }
        Ok(())
    }

    /// Link into `out`, a directory of its own; the log.
    fn link(&self, out: &str, cache: bool) -> Result<String, String> {
        let dir = self.path(out);
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let driver = || {
            let mut command = Command::new(format!("{}g++", self.config.prefix));
            command.current_dir(self.dir.path()).arg("-Baux/");
            command.arg(if self.config.lld { "-fuse-ld=lld" } else { "-fuse-ld=bfd" });
            command.args(["-Wl,--no-fork", "-Wl,--stats", "-Wl,--incremental"]);
            command.args(self.config.collects.then_some("-Wl,--gc-sections"));
            command.env("BALD_INTERNAL_REPLACE_SPACING", "0");
            if !cache {
                command.env("BALD_CACHE", "0");
            }
            command
        };
        let direct = self.units.len() - self.config.archived;
        let mut command = driver();
        command.arg("hub.o").args((0..direct).map(|i| format!("u{i}.o")));
        command.args((self.config.archived > 0).then_some("libu.a"));
        match self.config.shape {
            Shape::Pie => command.args(["-pie", "main.o", "-o"]).arg(format!("{out}/prog")),
            Shape::Fixed => command.args(["-no-pie", "main.o", "-o"]).arg(format!("{out}/prog")),
            Shape::Static => command.args(["-static", "main.o", "-o"]).arg(format!("{out}/prog")),
            Shape::Shared => command.args(["-shared", "-Wl,-soname,libfuzz.so", "-o"]).arg(format!("{out}/libfuzz.so")),
        };
        let run = |command: &mut Command| {
            let linked = output(command, 120)?;
            let log = String::from_utf8_lossy(&linked.stderr).into_owned();
            if linked.status.success() { Ok(log) } else { Err(format!("{command:?}: {log}")) }
        };
        let log = run(&mut command)?;
        if self.config.shape == Shape::Shared && !dir.join("prog").exists() {
            let mut main = driver();
            main.env("BALD_CACHE", "0").arg("main.o").arg(format!("{out}/libfuzz.so"));
            run(main.args(["-Wl,-rpath,$ORIGIN", "-o"]).arg(format!("{out}/prog")))?;
        }
        Ok(log)
    }

    fn image(&self, out: &str) -> PathBuf {
        self.path(out).join(if self.config.shape == Shape::Shared { "libfuzz.so" } else { "prog" })
    }

    fn run(&self, out: &str) -> Result<String, String> {
        let program = self.path(out).join("prog");
        match self.config.qemu {
            None => checked(&mut Command::new(program), 60),
            Some((qemu, sysroot)) => checked(Command::new(qemu).args(["-L", sysroot]).arg(program), 60),
        }
    }

    fn compare(&self) -> Result<(), String> {
        let (live, fresh) = (self.run("live"), self.run("fresh")?);
        if live.as_ref() != Ok(&fresh) {
            return Err(format!("the program prints {live:?}, not {fresh:?}"));
        }
        let (live, fresh) = (self.image("live"), self.image("fresh"));
        loads_like(&live, &fresh)?;
        let (held, wanted) = (names(&live)?, names(&fresh)?);
        // A patch may keep what a link that collects sections would not: a
        // constructor whose second name nothing says has gone out of use. And
        // where no object has small data, RISC-V's bound of it is anywhere.
        let differ = held
            .symmetric_difference(&wanted)
            .filter(|name| !self.config.collects || wanted.contains(*name))
            .filter(|name| !name.ends_with(" __SDATA_BEGIN__"));
        let differ: Vec<_> = differ.collect();
        if !differ.is_empty() {
            return Err(format!("symbols of one link only: {differ:?}"));
        }
        // GNU ld points the debug information of a dropped copy as long as the
        // kept one there too, and a debugger takes whichever it reads first.
        if self.config.debug && self.config.lld { lines(&live, &fresh) } else { Ok(()) }
    }
}

/// The global and weak definitions of an image, with their binding.
fn names(image: &Path) -> Result<BTreeSet<String>, String> {
    let listing = checked(Command::new("nm").args(["--defined-only", "--extern-only"]).arg(image), 60)?;
    let bounds = ["_end", "_edata", "__bss_start", "__TMC_END__", "edata", "end", "__data_start", "data_start"];
    let named = listing.lines().filter_map(|line| line.split_once(' ').map(|(_, name)| name.to_owned()));
    Ok(named.filter(|name| !bounds.iter().any(|bound| name.ends_with(&format!(" {bound}")))).collect())
}

/// Where a debugger finds each function both images have.
fn lines(live: &Path, fresh: &Path) -> Result<(), String> {
    let functions = |image: &Path| -> Result<BTreeMap<String, String>, String> {
        let listing = checked(Command::new("nm").args(["--defined-only", "--extern-only"]).arg(image), 60)?;
        let row = |line: &str| {
            let fields: Vec<_> = line.split_whitespace().collect();
            let ours = fields.len() == 3 && matches!(fields[1], "T" | "W") && fields[2].starts_with("_Z");
            ours.then(|| (fields[2].to_owned(), fields[0].to_owned()))
        };
        Ok(listing.lines().filter_map(row).collect())
    };
    let (here, there) = (functions(live)?, functions(fresh)?);
    let both: Vec<&String> = here.keys().filter(|name| there.contains_key(*name)).collect();
    let told = |image: &Path, table: &BTreeMap<String, String>| {
        let addresses = both.iter().map(|name| format!("0x{}", table[*name]));
        checked(Command::new("addr2line").args(["-f", "-e"]).arg(image).args(addresses), 60)
    };
    let (live, fresh) = (told(live, &here)?, told(fresh, &there)?);
    // Of a destructor's two names for one address it picks either.
    let one = |a: &str, b: &str| {
        let same = |table: &BTreeMap<String, String>| table.contains_key(a) && table.get(a) == table.get(b);
        // A copy equal to the one a full link keeps may stand for it: its
        // source, which each unit has to itself here, reads the same.
        let source = |place: &str| {
            let (file, line) = place.rsplit_once(':')?;
            let line = line.split(' ').next()?.parse::<usize>().ok()?.checked_sub(1)?;
            std::fs::read_to_string(file).ok()?.lines().nth(line).map(str::to_owned)
        };
        a == b || same(&here) && same(&there) || source(a).is_some_and(|text| source(b) == Some(text))
    };
    let differ = live.lines().zip(fresh.lines()).enumerate().find(|(_, (a, b))| !one(a, b));
    match differ {
        Some((at, (a, b))) => Err(format!("{} is at {a} for a debugger, not at {b}", both[at / 2])),
        None => Ok(()),
    }
}

/// Change one unit, or a shared definition in every unit that has it.
fn edit(units: &mut [Unit], rng: &mut Rng) -> String {
    let at = rng.below(units.len());
    let kind = rng.weighted(&[4, 2, 1, 6, 5, 3, 3, 1, 1, 2]);
    let unit = &mut units[at];
    let picked = |unit: &Unit, rng: &mut Rng| {
        let uses: Vec<usize> = unit.uses.keys().copied().collect();
        uses.get(rng.below(uses.len().max(1))).copied()
    };
    match kind {
        0 => unit.ops = rng.below(12),
        1 => unit.base += 1,
        2 => unit.more = rng.below(4),
        3 => {
            unit.uses.insert(rng.below(SHARED), rng.range(0, 6));
        }
        4 => {
            if let Some(n) = picked(unit, rng) {
                unit.uses.remove(&n);
            }
        }
        // A copy that is now another than the other objects'.
        5 => {
            if let Some(n) = picked(unit, rng) {
                unit.uses.insert(n, rng.range(0, 6));
            }
        }
        // A header's definition, and every object that has it.
        6 => {
            if let Some(n) = picked(unit, rng) {
                let variant = rng.range(0, 6);
                let having = units.iter_mut().filter_map(|unit| unit.uses.get_mut(&n));
                having.for_each(|copy| *copy = variant);
            }
        }
        7 => unit.data = rng.below(4),
        8 => unit.flags += 1,
        _ => {
            let to = rng.below(4);
            if !unit.points.remove(&to) {
                unit.points.insert(to);
            }
        }
    }
    format!("edit {kind} of u{at}")
}

fn number(name: &str) -> Option<u64> {
    std::env::var(format!("BALD_RELINK_FUZZ_{name}")).ok()?.parse().ok()
}

#[track_caller]
fn fuzz(config: &Config, steps: u64) {
    let long = number("STEPS");
    let (first, seeds) =
        (number("SEED").unwrap_or(1), number("SEEDS").unwrap_or(if long.is_some() { 1000 } else { 1 }));
    let deadline = number("SECONDS").map(|seconds| Instant::now() + Duration::from_secs(seconds));
    let (mut patched, mut linked, mut reasons) = (0, 0, BTreeMap::<String, u32>::new());
    for seed in first..first + seeds {
        if deadline.is_some_and(|deadline| Instant::now() > deadline) {
            break;
        }
        let mut rng = Rng::new(seed);
        let mut config = config.clone();
        let count = rng.range(4, 10) as usize;
        config.archived = if rng.chance(25) { rng.below(count / 2) } else { 0 };
        config.debug = rng.chance(50);
        let units = (0..count).map(|_| Unit::random(&mut rng)).collect();
        let dir = tempfile::Builder::new().prefix("bald-copies").tempdir().unwrap();
        std::fs::create_dir(dir.path().join("aux")).unwrap();
        let name = if config.lld { "ld.lld" } else { "ld.bfd" };
        make_file_link(bald_test_support_base::bald_bfd_executable(), dir.path().join("aux").join(name)).unwrap();
        let mut session = Session { dir, config, units, written: BTreeMap::new() };
        let mut history = Vec::new();
        let mut step = |session: &mut Session, what: String| -> Result<(), String> {
            history.push(what);
            session.build()?;
            let log = session.link("live", true)?;
            if history.len() > 1 {
                let route = ["replace-link", "patch-link", "null-link"].iter().any(|route| log.contains(route));
                (patched, linked) = (patched + u32::from(route), linked + 1);
                if let Some((_, reason)) = log.split_once("re-place declined: ") {
                    *reasons.entry(reason.lines().next().unwrap_or_default().to_owned()).or_default() += 1;
                }
            }
            session.link("fresh", false)?;
            session.compare().map_err(|e| format!("{e}\n{log}"))
        };
        let mut result = step(&mut session, "link".into());
        for _ in 0..long.unwrap_or(steps) {
            if result.is_err() {
                break;
            }
            let what = edit(&mut session.units, &mut rng);
            result = step(&mut session, what);
        }
        if let Err(error) = result {
            let config = format!("{:?}", session.config);
            let kept = session.dir.keep();
            panic!("seed {seed}, {config}, in {}: {history:?}\n{error}", kept.display());
        }
        if std::env::var_os("BALD_RELINK_FUZZ_KEEP").is_some() {
            eprintln!("seed {seed} is in {}", session.dir.keep().display());
        }
    }
    if long.is_some() {
        eprintln!("{config:?}: {patched} of {linked} edits patched; {reasons:#?}");
    }
}

fn config(prefix: &'static str, shape: Shape) -> Option<Config> {
    let qemu = match prefix {
        "aarch64-linux-gnu-" => Some(("qemu-aarch64-static", "/usr/aarch64-linux-gnu")),
        "riscv64-linux-gnu-" => Some(("qemu-riscv64-static", "/usr/riscv64-linux-gnu")),
        _ => None,
    };
    let runs = match qemu {
        None => elf_x86_64_host(),
        Some((qemu, sysroot)) => available(qemu) && Path::new(sysroot).join("lib/libstdc++.so.6").exists(),
    };
    if !runs || !available(&format!("{prefix}g++")) {
        eprintln!("skipping: needs {prefix}g++, its libraries and a way to run its programs");
        return None;
    }
    let levels = &["-O1", "-O0", "-O2", "-Os"];
    Some(Config { prefix, qemu, shape, lld: false, collects: false, debug: false, archived: 0, levels })
}

fn each(prefix: &'static str, steps: u64) {
    for shape in [Shape::Pie, Shape::Shared, Shape::Fixed, Shape::Static] {
        let Some(config) = config(prefix, shape) else { return };
        for (lld, collects) in [(false, false), (true, false), (false, true), (true, true)] {
            fuzz(&Config { lld, collects, ..config.clone() }, steps);
        }
    }
}

#[test]
fn x86_64_copies_match_scratch_links() {
    each("", 8);
}

#[test]
fn aarch64_copies_match_scratch_links() {
    each("aarch64-linux-gnu-", 4);
}

#[test]
fn riscv64_copies_match_scratch_links() {
    each("riscv64-linux-gnu-", 4);
}
