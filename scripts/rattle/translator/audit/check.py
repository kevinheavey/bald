"""Exercise the translator in a disposable workspace. No Bald or Rattle edits."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parents[1]
# Source lines are significant. Keep each case independently compilable.
CASES = {
    "signature": """const N: usize = 5;
fn len<const N: usize>(x: [u8; N]) -> usize { const { N }; x.len() }
pub fn result() -> usize { len::<3>(Default::default()) }
""",
    "line": """fn val<const N: usize>() -> usize { const { N } }
pub fn result() -> (usize, u32) { (val::<3>(), line!()) }
""",
    "shadow": """macro_rules! cfg { (target_feature="sse2") => { 1 }; ($($t:tt)*) => { 2 } }
pub fn result() -> usize { cfg!(target_feature="sse2") }
""",
    "tokens": """pub fn result() -> bool { stringify!(cfg!(target_feature="sse2")).contains("sse2") }
""",
    "return_type": """const N:usize=5;
fn make<const N:usize>()->Option<[u8; {N}]>{const {N};None}
pub fn result()->usize{make::<3>().unwrap_or_default().len()}
""",
    "column": """pub fn result()->(bool,u32){(cfg!(target_feature="sse2"),column!())}
""",
    "file": """pub fn result()->(bool,&'static str){(cfg!(target_feature="sse2"),file!())}
""",
    "caller": """#[track_caller]
fn here()->u32{std::panic::Location::caller().line()}
fn val<const N:usize>()->usize{
    const {N}
}
pub fn result()->(bool,usize,u32){(cfg!(target_feature="sse2"),val::<3>()+val::<4>(),here())}
""",
    "attribute_tokens": """pub fn result()->bool { stringify!(#[cfg(target_feature="sse2")]).contains("sse2") }
""",
    "pattern": """struct A<const N:u64>;
impl<const N:u64> A<N>{const SLOT:u64=N*2;}
trait Fallback{const SLOT:u64;}
impl Fallback for A<4>{const SLOT:u64=5;}
pub fn result()->bool{match A::<4>::SLOT {A::<4>::SLOT=>true,_=>false}}
""",
    "read_tokens": """struct A<const N:u64>;
impl<const N:u64> A<N>{const SLOT:u64=N*2;}
macro_rules! data{($e:expr)=>{($e,stringify!($e))}}
pub fn result()->(u64,&'static str){data!(A::<4>::SLOT)}
""",
    "derived_control": """struct A<const N:u64>;
impl<const N:u64> A<N>{
    const SLOT:u64=N*8-1;
    fn slot()->u64{const {assert!(N==4 || N==8);};Self::SLOT}
}
fn relay<const W:u64>()->u64{A::<W>::slot()}
macro_rules! read{($w:literal)=>{relay::<$w>()}}
pub fn result()->[u64;3]{[read!(8),relay::<4>(),read!(8)]}
""",
    "specialization_control": """fn val<const N: usize>() -> usize { const { N } }
pub fn result() -> usize { val::<3>() + val::<5>() }
""",
    "slice_inference_control": """pub fn result()->(bool,usize){
    let a=[1,2];
    let same=core::ptr::eq::<[u64]>(&a[..],&a[..]);
    (same,core::mem::size_of_val(&a[0]))
}
""",
    "raw_inference_control": """fn take(p:*const u8)->bool{!p.is_null()}
pub fn result()->bool{take(&1)}
""",
    "assertion_control": """fn take(_: *const u8)->bool{false}
pub fn result()->String{
    let payload=std::panic::catch_unwind(||assert!(take(&1))).unwrap_err();
    payload.downcast_ref::<&str>().unwrap().to_string()
}
""",
    "pointer_tokens": """macro_rules! data{($e:expr)=>{($e,stringify!($e))}}
fn take(p:*const u8)->bool{!p.is_null()}
pub fn result()->(bool,&'static str){data!(take(&1))}
""",
    "slice_control": """pub fn result() -> bool {
    let x = [1, 2];
    core::ptr::eq::<[i32]>(&x[..], &x[..1])
}
""",
    "inactive_control": """#[cfg(any())]
fn off()->bool{cfg!(target_feature="sse2")}
pub fn result()->bool{cfg!(target_feature="sse2")}
""",
    "cfg_control": """pub fn result() -> bool { cfg!(target_feature="sse2") }
""",
}


BLOCKERS = {
    "pointer_tokens": "opaque macro",
    "pattern": "used in a pattern", "read_tokens": "opaque macro input",
    "signature": "signature", "return_type": "signature",
    "column": "location", "file": "location", "caller": "location", "line": "location",
    "tokens": "opaque", "attribute_tokens": "opaque", "shadow": "shadowed",
}


def run(root, *args, **options):
    return subprocess.run(args, cwd=root, check=True, **options)


def observe(root, src):
    run(root, "rustc", "--edition=2024", "--crate-name=small", "--crate-type=rlib",
        "--cap-lints=allow", src, "-o", "libsmall.rlib")
    run(root, "rustc", "--edition=2024", "--extern", "small=libsmall.rlib",
        "driver.rs", "-o", "driver")
    return run(root, "./driver", stdout=subprocess.PIPE).stdout


def audit(root):
    tool = root / "scripts/rattle/translator"
    tool.mkdir(parents=True)
    for name in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(HERE / name, tool)
    for name in ["src", "compiler"]:
        shutil.copytree(HERE / name, tool / name)
    shutil.copy(HERE.parents[2] / "rust-toolchain.toml", root)
    (root / "Cargo.toml").write_text(
        '[package]\nname="small"\nversion="0.1.0"\nedition="2024"\n[workspace]\n')
    (root / "driver.rs").write_text('fn main(){println!("{:?}", small::result());}\n')
    src = root / "src/lib.rs"
    src.parent.mkdir()
    src.touch()
    run(root, "cargo", "generate-lockfile", "--offline")
    target = tool / "target"
    run(tool, "cargo", "build", "--quiet", "--locked", "--offline", "--target-dir", target)
    # Even a long-running check must use the exact source recorded in
    # its manifest. Simulate editing every adapter after building the binary.
    adapter_hashes = {}
    names = {"resolve": "adapter", "reach": "reach_adapter"}
    for path in sorted((tool / "compiler").glob("*.rs")):
        key = names.get(path.stem, path.stem) + "_sha256"
        adapter_hashes[key] = hashlib.sha256(path.read_bytes()).hexdigest()
        path.write_text('compile_error!("unbuilt adapter");\n')
    assert {"adapter_sha256", "reach_adapter_sha256"} <= adapter_hashes.keys()
    env = os.environ.copy()
    env.pop("RATTLE_ROOT", None)
    failures = 0
    latest = target / "selection"

    def report(status, files):
        folder = latest.resolve(strict=True)
        if "plan.json" in files:
            files = [*files, "cargo-units.json", "cargo-build.json"]
            assert json.loads((folder / "cargo-units.json").read_text())["roots"] == [0]
            assert json.loads((folder / "cargo-build.json").read_text()) == {"checked": False, "scripts": []}
        if "probes.json" in files:
            files = [*files, "coverage.json"]
            coverage = json.loads((folder / "coverage.json").read_text())
            assert coverage["selected"] == coverage["generated"] == 1 and not coverage["blockers"]
        meta = json.loads((folder / "invocation.json").read_text())
        assert meta["id"] == folder.name and meta["status"] == status, meta
        assert meta["tools"]["translator_sha256"]
        recorded = {k: v for k, v in meta["tools"].items() if k.endswith("_sha256")
                    and k not in {"translator_sha256", "rattle_sha256"}}
        assert recorded == adapter_hashes, recorded.keys() ^ adapter_hashes.keys()
        assert meta["sha256"] == {
            name: hashlib.sha256((folder / name).read_bytes()).hexdigest() for name in files
        }
        assert {p.name for p in folder.glob("*.json")} == {*files, "invocation.json"}
        return folder

    for name, source in CASES.items():
        src.write_text(source)
        expected = observe(root, src)
        plan = target / "selection/plan.json"
        cmd = [target / "debug/bald-rattle", "generate", "small"]
        proc = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True)
        if not plan.exists():
            raise RuntimeError(f"{name} failed before generating a plan\n{proc.stderr}")
        folder = report("failed" if proc.returncode else "succeeded", ["plan.json"])
        package = json.loads((folder / "plan.json").read_text())["packages"]["small"]
        if proc.returncode:
            if not package["blockers"]:
                raise RuntimeError(proc.stderr)
            print(name, "BLOCKED", package["blockers"][0].splitlines()[0])
            failures += int(name not in BLOCKERS or BLOCKERS[name] not in package["blockers"][0])
            continue
        stage = target / "isolated/rattle" / package["label"].removeprefix("//")
        actual = observe(root, stage / "src/lib.rs")
        changed = actual != expected
        missing = name.endswith("_control") and not package["transformations"]
        failures += int(changed or missing)
        status = "CHANGED" if changed else "NO REWRITE" if missing else "OK"
        print(name, status, expected.decode().strip(), "->", actual.decode().strip())
        if name == "derived_control":
            edits = package["transformations"]
            assert len(edits) == 2
            assert all(e["rule"] == "derived-constant" and e["values"] == [4, 8] for e in edits)
        if name == "inactive_control":
            assert 'fn off()->bool{cfg!(target_feature="sse2")}' in (stage / "src/lib.rs").read_text()
    # Exercise the actual CLI, including failure before the plan exists.
    cmd = target / "debug/bald-rattle"
    run(root, cmd, "probe", "small", env=env, capture_output=True)
    previous = report("succeeded", ["plan.json", "probes.json", "summary.json"])
    run(root, cmd, "generate", "small", env=env, capture_output=True)
    assert report("succeeded", ["plan.json"]) != previous
    failed = subprocess.run([cmd, "probe", "missing-package"], cwd=root, env=env, capture_output=True)
    assert failed.returncode
    report("failed", [])
    assert (previous / "probes.json").exists()
    print("report lifecycle OK")
    for key, flags in [("RUSTFLAGS", "-C target-feature=+avx2"),
                       ("CARGO_ENCODED_RUSTFLAGS", "-C\x1ftarget-cpu=x86-64-v3")]:
        override = dict(env)
        override.pop("CARGO_ENCODED_RUSTFLAGS", None)
        override[key] = flags
        proc = subprocess.run([cmd, "generate", "small"], cwd=root, env=override,
                              capture_output=True, text=True)
        assert proc.returncode and "unsupported Cargo target cfg override" in proc.stderr, proc.stderr
        report("failed", [])
    src.write_text('pub const VERSION: &str = env!(concat!("CARGO_", "PKG_VERSION"));')
    run(root, "cargo", "check", "--offline", "--locked", capture_output=True)
    proc = subprocess.run([cmd, "generate", "small"], cwd=root, env=env, capture_output=True)
    assert proc.returncode
    folder = report("failed", ["plan.json"])
    package = json.loads((folder / "plan.json").read_text())["packages"]["small"]
    assert "computed environment name" in package["blockers"][0], package
    print("Cargo override and computed environment guards OK")
    return int(bool(failures))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        raise SystemExit(audit(Path(folder)))
