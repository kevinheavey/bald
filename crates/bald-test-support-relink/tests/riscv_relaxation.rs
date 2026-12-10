#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_base::bald_executable;
use bald_test_support_relink_program::rng::Rng;

use bald_test_support_relink::exec::{checked, output};
use bald_test_support_relink::session::bytes_equal;

const GP: &str =
    ".globl gpinit\ngpinit:\n.option push\n.option norelax\n lla gp, __global_pointer$\n.option pop\n ret\n";
const TARGET: &str = "--target=riscv64-linux-gnu";

const MODES: &[(&[&str], &[&str])] = &[
    (&["-fno-pic", "-ftls-model=local-exec"], &["-e", "f0_0"]),
    (&["-fPIE", "-ftls-model=initial-exec"], &["-pie", "-e", "f0_0"]),
    (&["-fPIC"], &["-shared"]),
];

fn source(seed: u64, i: usize, count: u32, constants: [u32; 6]) -> String {
    let mut rng = Rng::new(seed);
    let mut code = String::new();
    for j in 0..count {
        writeln!(code, "extern int g{j}; extern __thread int t{j};").unwrap();
        for k in 0..3 {
            writeln!(code, "int f{j}_{k}(int);").unwrap();
        }
    }
    let [global, tls, text, first, second, third] = constants;
    writeln!(code, "int g{i} = {global}; __thread int t{i} = {tls};").unwrap();
    writeln!(code, "static const char s{i}[] = \"str{text:06}\";").unwrap();
    for (k, value) in [first, second, third].into_iter().enumerate() {
        writeln!(code, "int f{i}_{k}(int x) {{\n  if (x <= 0) return {value} + s{i}[3];").unwrap();
        if rng.chance(50) {
            writeln!(code, "  x -= {};", value % 7 + 1).unwrap();
        }
        let callee = rng.range(0, count);
        let function = rng.range(0, 3);
        let data = rng.range(0, count);
        let thread = rng.range(0, count);
        writeln!(code, "  int y = f{callee}_{function}(x - 1) + g{data} + t{thread};").unwrap();
        if rng.chance(40) {
            code.push_str("  __asm__ volatile(\".balign 16\");\n");
        }
        writeln!(code, "  return y ^ {value};\n}}").unwrap();
    }
    code
}

fn compile(clang: &Path, path: &Path, code: &str, flags: &[&str]) -> Result<PathBuf, String> {
    fs::write(path, code).map_err(|error| format!("{}: {error}", path.display()))?;
    let obj = path.with_extension("o");
    checked(Command::new(clang).arg(TARGET).args(flags).arg("-c").arg(path).arg("-o").arg(&obj), 60)?;
    Ok(obj)
}

fn link(linker: &Path, flags: &[&str], inputs: &[PathBuf], image: &Path, cache: &Path) -> Result<&'static str, String> {
    let mut command = Command::new(linker);
    command
        .env("BALD_CACHE", cache)
        .env("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0")
        .args(["--no-fork", "--stats"])
        .args(flags)
        .arg("-o")
        .arg(image)
        .args(inputs);
    let out = output(&mut command, 60)?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!("{command:?}: {}\n{}\n{stderr}", out.status, String::from_utf8_lossy(&out.stdout)));
    }
    for (marker, verdict) in [("replace-link", "replace"), ("patch-link", "patch"), ("null-link", "null")] {
        if stderr.contains(marker) {
            return Ok(verdict);
        }
    }
    Ok("full")
}

fn case(
    clang: &Path,
    linker: &Path,
    root: &Path,
    rng: &mut Rng,
    tally: &mut BTreeMap<&str, usize>,
) -> Result<(), String> {
    let count = rng.range(2, 5);
    let mode = rng.range(0, MODES.len() as u32) as usize;
    let (mode_cflags, mode_lflags) = MODES[mode];
    let mut cflags = [
        ["-O1", "-O2", "-Os"][rng.range(0, 3) as usize],
        ["-mcmodel=medlow", "-mcmodel=medany"][rng.range(0, 2) as usize],
    ]
    .to_vec();
    cflags.extend(mode_cflags);
    if rng.chance(50) {
        cflags.extend(["-ffunction-sections", "-fdata-sections"]);
    }
    for flag in ["-mno-relax", "-g"] {
        if rng.chance(50) {
            cflags.push(flag);
        }
    }
    let mut lflags: Vec<_> = ["--incremental", "--no-relax", "--gc-sections", "--emit-relocs", "--build-id"]
        .into_iter()
        .filter(|_| rng.chance(30))
        .collect();
    lflags.extend(mode_lflags);
    let seeds: Vec<_> = (0..count).map(|_| rng.next_u64()).collect();
    let mut constants: Vec<[u32; 6]> = (0..count).map(|_| std::array::from_fn(|_| rng.range(1, 1000))).collect();
    let names: Vec<_> = (0..count).map(|i| root.join(format!("f{i}.c"))).collect();
    let mut objects = Vec::new();
    for (i, path) in names.iter().enumerate() {
        objects.push(compile(clang, path, &source(seeds[i], i, count, constants[i]), &cflags)?);
    }
    if mode == 0 {
        objects.push(compile(clang, &root.join("gp.s"), GP, &[])?);
    }
    fs::create_dir(root.join("scratch")).map_err(|err| err.to_string())?;
    let image = root.join("out");
    let cache = root.join("out.cache");
    let scratch = root.join("scratch/out");
    link(linker, &lflags, &objects, &image, &cache)?;
    for _ in 0..4 {
        for _ in 0..rng.range(1, 3) {
            let index = rng.range(0, count) as usize;
            let k = rng.range(0, 6) as usize;
            let old = constants[index][k];
            let edits = [old + 1, old ^ 1, rng.range(1, 1000), rng.range(2000, 200000)];
            constants[index][k] = edits[rng.range(0, 4) as usize];
            compile(clang, &names[index], &source(seeds[index], index, count, constants[index]), &cflags)?;
        }
        let verdict = link(linker, &lflags, &objects, &image, &cache)?;
        *tally.entry(verdict).or_default() += 1;
        // Re-placement uses reserved patch segments that a scratch link does not have.
        if verdict == "replace" {
            break;
        }
        link(linker, &lflags, &objects, &scratch, Path::new("0"))?;
        bytes_equal(&image, &scratch).map_err(|err| format!("{verdict} relink ({cflags:?} {lflags:?}): {err}"))?;
    }
    Ok(())
}

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap_or_else(|_| panic!("invalid {name}={value}")))
}

#[test]
#[ignore = "requires a Bald binary and a Clang with RISC-V support"]
fn riscv64_relaxation_relinks_match_full_links() {
    let linker =
        std::env::var_os("BALD_TEST_LINKER").map_or_else(bald_executable, PathBuf::from).canonicalize().unwrap();
    let clang = PathBuf::from(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
    let mut tally = BTreeMap::new();
    let mut failures = Vec::new();
    let first = number("BALD_RISCV_RELINK_FIRST_SEED", 1);
    let seeds = number("BALD_RISCV_RELINK_SEEDS", 8);
    let cases = number("BALD_RISCV_RELINK_CASES", 6);
    for seed in first..first.checked_add(seeds).expect("RISC-V seed range overflow") {
        let mut rng = Rng::new(seed);
        for n in 0..cases {
            let temp = tempfile::Builder::new().prefix("bald-riscv-relink-").tempdir().unwrap();
            if let Err(error) = case(&clang, &linker, temp.path(), &mut rng, &mut tally) {
                failures.push(format!("seed {seed} case {n}: {error}\nartifacts: {}", temp.keep().display()));
            }
        }
    }
    println!("{tally:?}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(tally.contains_key("patch"), "no relink was patched");
}
