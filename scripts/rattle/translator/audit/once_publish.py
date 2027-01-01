"""Explore a reader vs. initializer and two contending initializers.

This is a two-thread publication model. The blocking section, failure and
futex scheduling are outside it. Wait yields, allowing a spurious wakeup.
Neither counters nor a simulated condition variable order payload reads.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

from cyclic import once, pinned_dependencies
from verified import ROOT

MODEL = ROOT / "audit/write_proofs/once.rs"
STOCK = Path(os.getenv("RATTLE_ROOT", os.getenv("RATTLE_TOOLCHAIN", "/workspace/rattle/rattle")))
INPUTS = {
    ROOT.parents[2] / "crates/bald-parallel-write/src/lib.rs":
        "26e6fe7eae04a9adf7496a74f5b197774ad232c3117e81efe2e2e84514321d7c",
    ROOT.parents[2] / "crates/bald-par/src/lib.rs":
        "a9477707425ca357b64d7d87586a7e87f1fcd3ceb34e09cb971d081e6b5cfc16",
    STOCK / "library/third_party/rust/std/src/sync/once.rt":
        "a0bebdb706d650786495cd431e2c2480af72275ef14905e61f24b83caa3999b4",
}


def source():
    for path, digest in INPUTS.items():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"review the publication model against {path}")
    stock = (STOCK / "library/third_party/rust/std/src/sync/once.rt").read_text()
    constants = stock[stock.index("const NEW:"):stock.index("/// Runs one closure")]
    complete = stock[stock.index("    fn complete("):stock.index("impl Debug")]
    begin = stock[stock.index("        loop {"):stock.index("    fn complete(")]
    call = stock[stock.index("        if !self.is_completed()"):stock.index("    /// The first caller")]
    check = stock[stock.index("    pub fn is_completed"):stock.index("    /// The first call")]
    # Remove specifications, change the closure bounds for Rust, then
    # keep the original atomic actions, branches and loop. With exactly
    # two contenders the single waiter may yield and retry.
    code = (constants + "impl Once {\n" + check + "    fn call_once(&self, work: impl FnOnce()) {\n"
            + call + "    fn begin(&self) -> bool {\n" + begin + complete)
    code = once(code, "futex::wait(&self.state, AWAITED);", "WITNESSES.fetch_or(4, Relaxed); thread::yield_now();")
    code = once(code, "futex::wake_all(&self.state);", "WITNESSES.fetch_or(8, Relaxed);")
    return once(MODEL.read_text(), "// Insert Once implementation here.", code)


def variants(code):
    return {
        "reader": once(code, "self.state.load(Acquire) == COMPLETED",
                       "self.state.load(Relaxed) == COMPLETED"),
        "waiter": once(code, "let seen = self.state.load(Acquire);",
                       "let seen = self.state.load(Relaxed);"),
        "publisher": once(code, "swap(COMPLETED, AcqRel)", "swap(COMPLETED, Relaxed)"),
        "duplicate": once(code, "if seen == NEW {\n                    return true;",
                          "if seen == NEW || seen == RUNNING {\n                    return true;"),
        "early": once(code, "work();\n            self.complete();", "self.complete();\n            work();"),
    }


def verify(root):
    code = source()
    (root / "Cargo.toml").write_text(
        '[workspace]\n[package]\nname="owner_model"\nversion="0.0.0"\nedition="2024"\n'
        '[dependencies]\nloom="=0.7.3"\n')
    (root / "Cargo.lock").write_bytes((ROOT.parents[2] / "Cargo.lock").read_bytes())
    (root / "src").mkdir()
    entry = root / "src/main.rs"
    env = {key: value for key, value in os.environ.items() if not key.startswith("LOOM_")}
    env.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0", CARGO_TARGET_DIR=str(root / "target"))
    for name, text in {"stock": code, **variants(code)}.items():
        entry.write_text(text)
        flags = [] if name == "stock" else ["--locked"]
        subprocess.run(["cargo", "build", "-q", *flags, "--offline", "-j1"], cwd=root, env=env, check=True)
        pinned_dependencies(root)
        run = subprocess.run([root / "target/debug/owner_model"], cwd=root, env=env,
                             capture_output=True, text=True, timeout=120)
        if entry.read_text() != text or source() != code:
            raise ValueError("model changed")
        if name == "stock":
            counts = re.fullmatch(r"observer (\d+)\ncontenders (\d+)\n", run.stdout)
            if run.returncode or run.stderr or not counts or min(map(int, counts.groups())) < 2:
                raise ValueError(f"publication exploration failed {run.stderr[:500]}")
            print(run.stdout, end="", flush=True)
        else:
            if run.returncode != 101 or "Causality violation:" not in run.stderr:
                raise ValueError(f"unexpected outcome for {name}: {run.stderr[:500]}")
            print(name, "rejected", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        verify(Path(directory))
