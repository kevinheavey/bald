#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_base::bald_executable;
use bald_test_support_relink_rng::Rng;

use bald_test_support_relink::exec::{checked, output};
use bald_test_support_relink::session::bytes_equal;

const TARGET: &str = "--target=riscv64-linux-gnu";

const STATIC: usize = 0;
const SHARED: usize = 2;
const MODES: &[(&[&str], &[&str])] = &[
    (&["-fno-pic", "-ftls-model=local-exec"], &[]),
    (&["-fPIE", "-ftls-model=initial-exec"], &["-pie", INTERPRETER]),
    (&["-fPIC"], &["-shared"]),
];
const INTERPRETER: &str = "--dynamic-linker=/lib/ld-linux-riscv64-lp64d.so.1";
const SYSROOT: &str = "/usr/riscv64-linux-gnu";

/// Prints what a few of the functions return. A static program points `tp` at
/// the TLS initialization image; the dynamic loader sets it for the others.
const START: &str = r#"
int f0_0(int); int f0_2(int); int f1_1(int);
__asm__(".globl _start\n_start:\n.option push\n.option norelax\n lla gp, __global_pointer$\n.option pop\n tail start\n");
#ifdef STATIC
extern const char __ehdr_start[];
static void set_tp(void) {
  const char *header = __ehdr_start + *(const long *)(__ehdr_start + 32);
  while (*(const int *)header != 7) header += 56;
  __asm__ volatile("mv tp, %0" :: "r"(*(const long *)(header + 16)));
}
#else
static void set_tp(void) {}
#endif
static long call(long number, long a, long b, long c) {
  register long a0 __asm__("a0") = a, a1 __asm__("a1") = b, a2 __asm__("a2") = c, a7 __asm__("a7") = number;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
  return a0;
}
__attribute__((used, noreturn)) void start(void) {
  set_tp();
  int results[] = {f0_0(9), f0_2(6), f1_1(7)};
  call(64, 1, (long)results, sizeof results);
  for (;;) call(93, 0, 0, 0);
}
"#;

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

/// What the image prints under qemu. A shared library runs through a program that `linker` links against it.
fn run(linker: &Path, qemu: &Path, start: &Path, image: &Path, shared: bool) -> Result<Vec<u8>, String> {
    let mut program = image.to_path_buf();
    if shared {
        program.set_extension("run");
        // The library's TLS accesses call the loader's __tls_get_addr, which allocates with libc's calloc.
        let [loader, libc] =
            ["ld-linux-riscv64-lp64d.so.1", "libc.so.6"].map(|name| Path::new(SYSROOT).join("lib").join(name));
        link(linker, &["-pie", INTERPRETER], &[start.into(), image.into(), loader, libc], &program, Path::new("0"))?;
    }
    let out = output(Command::new(qemu).args(["-L", SYSROOT]).arg(&program), 60)?;
    if !out.status.success() || out.stdout.len() != 12 {
        return Err(format!(
            "{}: {}, {} bytes\n{}",
            program.display(),
            out.status,
            out.stdout.len(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout)
}

fn case(
    clang: &Path,
    linker: &Path,
    qemu: &Path,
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
    let start_flags: &[&str] = if mode == STATIC { &["-DSTATIC", "-fno-pic"] } else { &["-fPIE"] };
    let start = compile(clang, &root.join("start.c"), START, &[&["-O1", "-ffreestanding"], start_flags].concat())?;
    if mode != SHARED {
        objects.push(start.clone());
    }
    fs::create_dir(root.join("scratch")).map_err(|err| err.to_string())?;
    let image = root.join("out");
    let cache = root.join("out.cache");
    let scratch = root.join("scratch/out");
    link(linker, &lflags, &objects, &image, &cache)?;
    let mut replaced = false;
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
        link(linker, &lflags, &objects, &scratch, Path::new("0"))?;
        // Re-placement uses reserved patch segments that a scratch link does not have, so from
        // there until the next full link only behaviour is comparable.
        replaced = verdict == "replace" || replaced && verdict != "full";
        let compared = if replaced {
            let [relinked, full] = [&image, &scratch].map(|image| run(linker, qemu, &start, image, mode == SHARED));
            let (relinked, full) = (relinked?, full?);
            if relinked == full { Ok(()) } else { Err(format!("printed {relinked:?}, a full link {full:?}")) }
        } else {
            bytes_equal(&image, &scratch)
        };
        compared.map_err(|err| format!("{verdict} relink ({cflags:?} {lflags:?}): {err}"))?;
    }
    Ok(())
}

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap_or_else(|_| panic!("invalid {name}={value}")))
}

#[test]
#[ignore = "requires a Bald binary, a Clang with RISC-V support, qemu-riscv64 and a RISC-V sysroot"]
fn riscv64_relaxation_relinks_match_full_links() {
    let linker =
        std::env::var_os("BALD_TEST_LINKER").map_or_else(bald_executable, PathBuf::from).canonicalize().unwrap();
    let clang = PathBuf::from(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
    let path = std::env::var_os("PATH").unwrap_or_default();
    let qemu = std::env::split_paths(&path)
        .flat_map(|dir| ["qemu-riscv64", "qemu-riscv64-static"].map(|name| dir.join(name)))
        .find(|path| path.is_file())
        .expect("qemu-riscv64 or qemu-riscv64-static on PATH");
    let mut tally = BTreeMap::new();
    let mut failures = Vec::new();
    let first = number("BALD_RISCV_RELINK_FIRST_SEED", 1);
    let seeds = number("BALD_RISCV_RELINK_SEEDS", 8);
    let cases = number("BALD_RISCV_RELINK_CASES", 6);
    for seed in first..first.checked_add(seeds).expect("RISC-V seed range overflow") {
        let mut rng = Rng::new(seed);
        for n in 0..cases {
            let temp = tempfile::Builder::new().prefix("bald-riscv-relink-").tempdir().unwrap();
            if let Err(error) = case(&clang, &linker, &qemu, temp.path(), &mut rng, &mut tally) {
                failures.push(format!("seed {seed} case {n}: {error}\nartifacts: {}", temp.keep().display()));
            }
        }
    }
    println!("{tally:?}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(tally.contains_key("patch"), "no relink was patched");
    assert!(tally.contains_key("replace"), "no relink was re-placed");
}
