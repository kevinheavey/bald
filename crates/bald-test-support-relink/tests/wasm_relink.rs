use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread::sleep;
use std::time::Duration;

use bald_test_support_base::bald_executable;
use bald_test_support_relink::exec::{available, checked, output};
use bald_test_support_relink::session::bytes_equal;
use bald_test_support_relink_program::rng::Rng;

struct Mode {
    name: &'static str,
    compile: &'static [&'static str],
    link: &'static [&'static str],
}

const MODES: [Mode; 4] = [
    Mode { name: "static", compile: &[], link: &[] },
    Mode { name: "pie", compile: &["-fPIC"], link: &["--experimental-pic", "-pie"] },
    Mode { name: "shared", compile: &["-fPIC"], link: &["--experimental-pic", "--shared"] },
    Mode {
        name: "threads",
        compile: &["-matomics", "-mbulk-memory", "-pthread"],
        link: &["--shared-memory", "--import-memory", "--max-memory=1048576"],
    },
];
const OPTIONAL_FLAGS: [&str; 8] = [
    "--incremental",
    "--emit-relocs",
    "--no-gc-sections",
    "--export-dynamic",
    "--export-all",
    "--strip-debug",
    "--build-id=0x1234",
    "--no-merge-data-segments",
];

#[derive(Clone, Copy, Debug)]
enum Inputs {
    Objects,
    Archive,
    WholeArchive,
    StartLib,
    Repeated,
}

struct Tools {
    clang: OsString,
    ar: OsString,
    node: Option<OsString>,
    bald: PathBuf,
}

struct Unit {
    seed: u64,
    constants: [u32; 8],
    steps: [u32; 3],
    /// The length of the unit's array: a change moves data, which Bald
    /// re-places in codegen units rather than patches.
    length: u32,
    /// Compiled with -msimd128: the module's target features follow.
    simd: bool,
}

impl Unit {
    fn new(rng: &mut Rng) -> Self {
        let seed = rng.next_u64();
        Self {
            seed,
            constants: std::array::from_fn(|_| rng.range(1, 999)),
            steps: std::array::from_fn(|_| rng.range(0, 4)),
            length: 4,
            simd: seed & 2 != 0,
        }
    }

    fn source(&self, index: usize, count: u32, tls: bool) -> String {
        let mut calls = Rng::new(self.seed);
        let [a, b, c, d, text, x, y, z] = self.constants;
        let mut source = String::new();
        for other in 0..count {
            for func in 0..3 {
                writeln!(source, "int f{other}_{func}(int);").unwrap();
            }
        }
        let storage = if tls { "_Thread_local" } else { "static" };
        writeln!(source, "int g{index}[{}] = {{{a},{b},{c},{d}}};", self.length).unwrap();
        writeln!(source, "const char s{index}[] = \"s{text:06}\";").unwrap();
        writeln!(source, "{storage} int counter{index};").unwrap();
        for (k, (value, steps)) in [x, y, z].into_iter().zip(self.steps).enumerate() {
            writeln!(source, "__attribute__((noinline)) int f{index}_{k}(int x) {{").unwrap();
            writeln!(source, "  if (x <= 0) return {value} + s{index}[2] + g{index}[x & 3];").unwrap();
            writeln!(source, "  int a = x; counter{index} += {};", value % 9).unwrap();
            for step in 0..steps {
                writeln!(source, "  a = (a * {}) ^ (a >> {});", 3 + step, 1 + step).unwrap();
            }
            let callee = calls.range(0, count);
            let function = calls.range(0, 3);
            writeln!(source, "  return f{callee}_{function}(x - 1) ^ ({value} * a) ^ counter{index};\n}}").unwrap();
        }
        if index == 0 {
            source.push_str("__attribute__((export_name(\"run\"))) int run(void) { return f0_0(7); }\n");
        }
        source
    }

    fn edit(&mut self, rng: &mut Rng) {
        if rng.chance(40) {
            let step = &mut self.steps[rng.range(0, 3) as usize];
            *step = if rng.chance(50) { step.saturating_sub(1) } else { (*step + 1).min(5) };
        } else if rng.chance(25) {
            // Moving data makes the edit a re-place, which must also keep
            // the target features right.
            self.length = rng.range(4, 16);
            self.simd ^= rng.chance(40);
        } else {
            let old = &mut self.constants[rng.range(0, 8) as usize];
            let options = [*old + 1, *old ^ 1, rng.range(1, 999), rng.range(1000, 100000)];
            *old = options[rng.range(0, 4) as usize];
        }
    }
}

struct Case<'a> {
    root: &'a Path,
    tools: &'a Tools,
    /// Units named like rustc's codegen units, which Bald may re-place:
    /// rewrite in an image that is then not the scratch link's bytes.
    rcgu: bool,
    wide: bool,
    mode: &'static Mode,
    shape: Inputs,
    units: Vec<Unit>,
    compile_flags: Vec<&'static str>,
    link_flags: Vec<&'static str>,
}

impl<'a> Case<'a> {
    fn new(root: &'a Path, tools: &'a Tools, rng: &mut Rng) -> Self {
        let count = rng.range(2, 5);
        let wide = rng.range(0, 3) == 2;
        let mode = &MODES[rng.range(0, MODES.len() as u32) as usize];
        let target = if wide { "--target=wasm64" } else { "--target=wasm32" };
        let mut compile_flags = vec![target, ["-O0", "-O1", "-O2", "-Os"][rng.range(0, 4) as usize]];
        compile_flags.extend([&[][..], &["-g"], &["-ffunction-sections", "-fdata-sections"]][rng.range(0, 3) as usize]);
        compile_flags.extend(mode.compile);
        let mut link_flags: Vec<_> = OPTIONAL_FLAGS.into_iter().filter(|_| rng.chance(30)).collect();
        link_flags.extend(mode.link);
        if wide {
            link_flags.push("-mwasm64");
        }
        let mut shape = [Inputs::Objects, Inputs::Archive, Inputs::WholeArchive, Inputs::StartLib, Inputs::Repeated]
            [rng.range(0, 5) as usize];
        if count < 3 && matches!(shape, Inputs::Archive | Inputs::WholeArchive | Inputs::StartLib) {
            shape = Inputs::Objects;
        }
        if matches!(shape, Inputs::Repeated) {
            link_flags.push("--allow-multiple-definition");
        }
        let units: Vec<Unit> = (0..count).map(|_| Unit::new(rng)).collect();
        // From a draw already made, so a seed's other choices stay as they were.
        let rcgu = units[0].seed % 2 == 1;
        // Re-places need the room an incremental link keeps.
        if rcgu && !link_flags.contains(&"--incremental") {
            link_flags.push("--incremental");
        }
        Self { root, tools, rcgu, wide, mode, shape, units, compile_flags, link_flags }
    }

    fn object(&self, index: usize) -> PathBuf {
        self.root.join(if self.rcgu { format!("f{index}.rcgu.o") } else { format!("f{index}.o") })
    }

    fn compile(&self, index: usize) -> Result<(), String> {
        let path = self.root.join(format!("f{index}.c"));
        let text = self.units[index].source(index, self.units.len() as u32, self.mode.name == "threads");
        fs::write(&path, text).map_err(|error| format!("{}: {error}", path.display()))?;
        checked(
            Command::new(&self.tools.clang)
                .args(&self.compile_flags)
                .args(self.units[index].simd.then_some("-msimd128"))
                .arg("-c")
                .arg(path)
                .arg("-o")
                .arg(self.object(index)),
            60,
        )?;
        Ok(())
    }

    fn pack(&self) -> Result<(), String> {
        if matches!(self.shape, Inputs::Archive | Inputs::WholeArchive) {
            checked(
                Command::new(&self.tools.ar)
                    .arg("rc")
                    .arg(self.root.join("lib.a"))
                    .args((2..self.units.len()).map(|index| self.object(index))),
                60,
            )?;
        }
        Ok(())
    }

    fn link(&self, image: &Path, cache: &Path) -> Result<&'static str, String> {
        let mut command = Command::new(&self.tools.bald);
        command
            .env("BALD_CACHE", cache)
            .env("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0")
            .args(["-flavor", "wasm", "--stats", "--no-entry"])
            .args(&self.link_flags)
            .arg("-o")
            .arg(image)
            .arg(self.object(0))
            .arg(self.object(1));
        let tail = (2..self.units.len()).map(|i| self.object(i));
        match self.shape {
            Inputs::Objects => {
                command.args(tail);
            }
            Inputs::Archive => {
                command.arg(self.root.join("lib.a"));
            }
            Inputs::WholeArchive => {
                command.arg("--whole-archive").arg(self.root.join("lib.a")).arg("--no-whole-archive");
            }
            Inputs::StartLib => {
                command.arg("--start-lib").args(tail).arg("--end-lib");
            }
            Inputs::Repeated => {
                command.args(tail).arg(self.object(self.units.len() - 1));
            }
        }
        let result = output(&mut command, 60)?;
        let stderr = String::from_utf8_lossy(&result.stderr);
        if !result.status.success() {
            return Err(format!("{command:?}: {}\n{stderr}", result.status));
        }
        for (marker, verdict) in [("patch-link", "patch"), ("null-link", "null"), ("replace-link", "replace")] {
            if stderr.contains(marker) {
                return Ok(verdict);
            }
        }
        Ok("full")
    }

    fn run(&mut self, rng: &mut Rng, tally: &mut BTreeMap<&str, usize>) -> Result<(), String> {
        for index in 0..self.units.len() {
            self.compile(index)?;
        }
        self.pack()?;
        fs::create_dir(self.root.join("scratch")).map_err(|err| err.to_string())?;
        let image = self.root.join("out.wasm");
        let cache = self.root.join("out.cache");
        let scratch = self.root.join("scratch/out.wasm");
        self.link(&image, &cache)?;
        // Since a re-place, until a full link: the image keeps its layout.
        let mut diverged = false;
        for _ in 0..4 {
            for _ in 0..rng.range(1, 3) {
                let index = rng.range(0, self.units.len() as u32) as usize;
                self.units[index].edit(rng);
                self.compile(index)?;
            }
            self.pack()?;
            let verdict = self.link(&image, &cache)?;
            *tally.entry(verdict).or_default() += 1;
            diverged = match verdict {
                "replace" => true,
                "full" => false,
                _ => diverged,
            };
            self.link(&scratch, Path::new("0"))?;
            // A re-placed image differs in layout: it must agree in what
            // it imports, exports and declares, and in what it does.
            let same = if diverged { same_facts(&image, &scratch) } else { bytes_equal(&image, &scratch) };
            same.map_err(|error| {
                format!(
                    "{verdict} relink ({}, {:?}, {:?} {:?}, rcgu {}): {error}",
                    self.mode.name, self.shape, self.compile_flags, self.link_flags, self.rcgu
                )
            })?;
            if (verdict == "patch" || diverged)
                && !self.wide
                && self.mode.name == "static"
                && let Some(node) = &self.tools.node
            {
                let run = |image: &Path| {
                    checked(
                        Command::new(node).args(["-e",
                            "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\nconsole.log(new WebAssembly.Instance(m, {env: {}}).exports.run());",
                        ]).arg(image),
                        60,
                    )
                };
                let ran = run(&image)?;
                if diverged && ran != run(&scratch)? {
                    return Err(format!("the re-placed image's run() differs from the scratch link's: {ran}"));
                }
            }
        }
        Ok(())
    }
}

/// What a module imports and exports, its target features and producers,
/// and the names it gives functions, each sorted: what a re-placed image
/// must share with the scratch link, whatever its layout (it may also
/// name the dead functions it keeps).
#[derive(Debug, Default, PartialEq)]
struct Facts {
    imports: Vec<String>,
    exports: Vec<String>,
    features: Vec<String>,
    producers: Vec<String>,
    function_names: Vec<String>,
}

fn facts(path: &Path) -> Result<Facts, String> {
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let truncated = || format!("{} is truncated", path.display());
    let leb = |p: &mut usize| -> Result<usize, String> {
        let (mut value, mut shift) = (0usize, 0);
        loop {
            let byte = *bytes.get(*p).ok_or_else(truncated)?;
            *p += 1;
            value |= usize::from(byte & 0x7f) << shift;
            shift += 7;
            if byte < 0x80 {
                return Ok(value);
            }
        }
    };
    let name = |p: &mut usize| -> Result<String, String> {
        let len = leb(p)?;
        let text = bytes.get(*p..*p + len).ok_or_else(truncated)?;
        *p += len;
        Ok(String::from_utf8_lossy(text).into_owned())
    };
    let byte = |p: &mut usize| -> Result<u8, String> {
        *p += 1;
        bytes.get(*p - 1).copied().ok_or_else(truncated)
    };
    let (mut facts, mut types, mut p) = (Facts::default(), Vec::new(), 8);
    while p < bytes.len() {
        let id = byte(&mut p)?;
        let end = leb(&mut p)? + p;
        let mut q = p;
        match id {
            1 => {
                for _ in 0..leb(&mut q)? {
                    byte(&mut q)?;
                    let params: Vec<u8> = (0..leb(&mut q)?).map(|_| byte(&mut q)).collect::<Result<_, _>>()?;
                    let results: Vec<u8> = (0..leb(&mut q)?).map(|_| byte(&mut q)).collect::<Result<_, _>>()?;
                    types.push(format!("{params:x?}->{results:x?}"));
                }
            }
            2 => {
                for _ in 0..leb(&mut q)? {
                    let (module, field) = (name(&mut q)?, name(&mut q)?);
                    let what = match byte(&mut q)? {
                        0 => types.get(leb(&mut q)?).cloned().unwrap_or_default(),
                        1 => {
                            byte(&mut q)?;
                            let flags = leb(&mut q)?;
                            (0..1 + (flags & 1)).try_for_each(|_| leb(&mut q).map(drop))?;
                            "table".into()
                        }
                        2 => {
                            let flags = leb(&mut q)?;
                            (0..1 + (flags & 1)).try_for_each(|_| leb(&mut q).map(drop))?;
                            format!("memory {flags}")
                        }
                        3 => format!("global {:x} {}", byte(&mut q)?, byte(&mut q)?),
                        kind => format!("kind {kind} {} {}", byte(&mut q)?, leb(&mut q)?),
                    };
                    facts.imports.push(format!("{module}.{field} {what}"));
                }
            }
            7 => {
                for _ in 0..leb(&mut q)? {
                    let export = name(&mut q)?;
                    facts.exports.push(format!("{export} {}", byte(&mut q)?));
                    leb(&mut q)?;
                }
            }
            0 => match name(&mut q)?.as_str() {
                "target_features" => {
                    for _ in 0..leb(&mut q)? {
                        facts.features.push(format!("{}{}", byte(&mut q)? as char, name(&mut q)?));
                    }
                }
                "producers" => {
                    for _ in 0..leb(&mut q)? {
                        let field = name(&mut q)?;
                        for _ in 0..leb(&mut q)? {
                            facts.producers.push(format!("{field}: {} {}", name(&mut q)?, name(&mut q)?));
                        }
                    }
                }
                "name" => {
                    while q < end {
                        let (sub, len) = (byte(&mut q)?, leb(&mut q)?);
                        if sub == 1 {
                            let mut r = q;
                            for _ in 0..leb(&mut r)? {
                                leb(&mut r)?;
                                facts.function_names.push(name(&mut r)?);
                            }
                        }
                        q += len;
                    }
                }
                _ => {}
            },
            _ => {}
        }
        p = end;
    }
    for list in [&mut facts.imports, &mut facts.exports, &mut facts.features, &mut facts.producers] {
        list.sort();
    }
    facts.function_names.sort();
    facts.function_names.dedup();
    Ok(facts)
}

fn same_facts(live: &Path, scratch: &Path) -> Result<(), String> {
    let (mut live, scratch) = (facts(live)?, facts(scratch)?);
    // A re-place keeps the bodies it leaves dead, and their names.
    live.function_names.retain(|name| scratch.function_names.contains(name));
    if live == scratch {
        return Ok(());
    }
    Err(format!("the re-placed image's facts differ from the scratch link's:\n{live:#?}\n{scratch:#?}"))
}

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap_or_else(|_| panic!("invalid {name}={value}")))
}

fn remove_case(path: &Path) {
    // A forked linker worker can finish writing its cache after the parent exits.
    for _ in 0..100 {
        match fs::remove_dir_all(path) {
            Ok(()) => return,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
            Err(_) => sleep(Duration::from_millis(100)),
        }
    }
    fs::remove_dir_all(path).unwrap();
}

#[test]
#[ignore = "requires Bald, Clang with WebAssembly support, and llvm-ar"]
fn wasm_relinks_match_scratch_links() {
    let bald = std::env::var_os("BALD_TEST_LINKER").map_or_else(bald_executable, PathBuf::from).canonicalize().unwrap();
    let tools = Tools {
        clang: std::env::var_os("CLANG").unwrap_or_else(|| OsStr::new("clang").into()),
        ar: std::env::var_os("LLVM_AR").unwrap_or_else(|| OsStr::new("llvm-ar").into()),
        node: std::env::var_os("NODE").or_else(|| available("node").then(|| "node".into())),
        bald,
    };
    let keep = std::env::var_os("BALD_WASM_RELINK_DIRECTORY").map(PathBuf::from);
    if let Some(path) = &keep {
        fs::create_dir_all(path).unwrap();
    }
    let first = number("BALD_WASM_RELINK_FIRST_SEED", 1);
    let seeds = number("BALD_WASM_RELINK_SEEDS", 8);
    let cases = number("BALD_WASM_RELINK_CASES", 6);
    let mut tally = BTreeMap::new();
    let mut failures = Vec::new();
    for seed in first..first.checked_add(seeds).expect("Wasm seed range overflow") {
        let mut rng = Rng::new(seed);
        for n in 0..cases {
            let path = if let Some(directory) = &keep {
                let path = directory.join(format!("{seed}-{n}"));
                fs::create_dir(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
                path
            } else {
                tempfile::Builder::new().prefix("bald-wasm-relink-").tempdir().unwrap().keep()
            };
            match Case::new(&path, &tools, &mut rng).run(&mut rng, &mut tally) {
                Err(error) => failures.push(format!("seed {seed} case {n}: {error}\nartifacts: {}", path.display())),
                Ok(()) if keep.is_none() => remove_case(&path),
                Ok(()) => {}
            }
        }
    }
    println!("{tally:?}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(tally.contains_key("patch"), "no relink was patched");
}
