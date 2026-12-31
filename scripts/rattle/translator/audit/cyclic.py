"""Exercise the private cyclic owner independently of the compiler's caller checks."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from linux_std import LIBRARIES
from verified import ROOT, WORKSPACE

TEMPLATE = ROOT / "src/cyclic/owner.rs.in"
CLIENTS = {p: ROOT / f"audit/cyclic_{p}.rs" for p in ("threads", "unwind", "model")}
IMPORT = "use std::sync::{Arc, Weak};"
EXPECTED = {"threads": b"50 drops\n", "unwind": b"storage 128 64\nconstructor and destructor unwind ok\n"}


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one {old}")
    return text.replace(old, new)


def client(text, helper):
    body = once(text, IMPORT, "")
    for name, handle in [("Weak", "Observer"), ("Arc", "Owner")]:
        body, count = re.subn(rf"\b{name}\b", "__BaldCyclic" + handle, body)
        if not count:
            raise ValueError("missing cyclic handle")
    return body + "\n" + helper


def execute(binary, expected, env=None):
    p = subprocess.run([binary], capture_output=True, timeout=60, env=env)
    if p.returncode or p.stdout != expected or p.stderr:
        raise ValueError(f"unexpected cyclic run {p.returncode} {p.stdout[:100]} {p.stderr[:300]}")


def clients(root, helper, sources):
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", ASAN_OPTIONS="detect_leaks=1")
    # Exercise the real std implementation and the generated helper. Only
    # the Rust builds can exercise unwinding and the allocation monitor.
    for name, expected in EXPECTED.items():
        for mode, source in [("std", sources[name]), ("local", client(sources[name], helper))]:
            binary = root / f"{name}_{mode}"
            rs = binary.with_suffix(".rs")
            rs.write_text(source)
            subprocess.run(["rustc", "--edition=2024", "-Copt-level=1", "-Zsanitizer=address", "-o", binary, rs],
                           env=env, check=True)
            execute(binary, expected, env)
    binary = root / "cyclic"
    options = [WORKSPACE / "build/rattle", "build", "--unproved", "--crate-name", "cyclic", "--threads", "1",
               "--output", binary, "--library-crates", ",".join(LIBRARIES), "--edition", "cyclic/2024",
               "--no-debug-assertions", "cyclic",
               *(f"{n}={WORKSPACE}/bazel-bin/library/{n}/{n}.rti" for n in LIBRARIES)]
    subprocess.run([*options, f"cyclic={root / 'threads_local.rs'},core,std"], check=True)
    for _ in range(5):
        execute(binary, EXPECTED["threads"])


def model_source(helper):
    code = once(helper, "use ::core::sync::atomic::", "use ::loom::sync::atomic::")
    # A tracker in the slot lets Loom observe a skipped final release,
    # including when the contained value was already dropped.
    code = once(code, "struct Slot<T> {", "struct Slot<T> { _allocation: ::loom::sync::Arc<()>,")
    return once(code, "Box::new(Slot {", "Box::new(Slot { _allocation: ::loom::sync::Arc::new(()),")


def controls(code):
    return {
        "publish": once(code, "owners.fetch_add(1, Release)", "owners.fetch_add(1, Relaxed)"),
        "upgrade": once(code, "old + 1, Acquire, Relaxed", "old + 1, Relaxed, Relaxed"),
        "last_owner": once(code, "fence(Acquire);\n                // Hold through", "// Hold through"),
        "implicit_observer": once(code, "let _implicit = Observer(self.0);", ""),
    }


def pinned_dependencies(root):
    def crates(folder):
        entries = tomllib.loads((folder / "Cargo.lock").read_text())["package"]
        return {(p["name"], p["version"], p.get("source"), p.get("checksum")) for p in entries}
    actual = crates(root) - {("owner_model", "0.0.0", None, None)}
    if (not actual.issubset(crates(ROOT.parents[2])) or any(not checksum for _, _, _, checksum in actual)
            or not any(k == "loom" and version == "0.7.3" for k, version, _, _ in actual)):
        raise ValueError("unexpected Loom dependency")


def model(root, helper, scenario):
    (root / "Cargo.toml").write_text(
        '[workspace]\n[package]\nname="owner_model"\nversion="0.0.0"\nedition="2024"\n'
        '[dependencies]\nloom="=0.7.3"\n')
    (root / "Cargo.lock").write_bytes((ROOT.parents[2] / "Cargo.lock").read_bytes())
    (root / "src").mkdir()
    main = root / "src/main.rs"
    code = model_source(helper)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LOOM_")}
    env.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0", CARGO_TARGET_DIR=str(root / "target"))
    binary = root / "target/debug/owner_model"
    counts = []
    for name, variant in {"actual": code, **controls(code)}.items():
        main.write_text(variant + "\n" + scenario)
        # The initial offline build prunes the full workspace lock to
        # these inputs. Check every retained registry checksum.
        flags = [] if name == "actual" else ["--locked"]
        subprocess.run(["cargo", "build", "-q", *flags, "--offline", "-j1"], cwd=root, env=env, check=True)
        if name == "actual":
            pinned_dependencies(root)
        result = subprocess.run([binary], env=env, capture_output=True, text=True, timeout=120)
        if name == "actual":
            m = re.fullmatch(r"models \[(\d+), (\d+)\]\n", result.stdout)
            if result.returncode or result.stderr or not m or min(map(int, m.groups())) < 2:
                raise ValueError(f"cyclic owner model failed {result.stderr[:300]}")
            counts = list(map(int, m.groups()))
        else:
            reason = "Arc leaked." if name == "implicit_observer" else "Causality violation:"
            if result.returncode != 101 or reason not in result.stderr:
                raise ValueError(f"unrecognized control result for {name} {result.stderr[:300]}")
    return counts


def main():
    template = TEMPLATE.read_text()
    sources = {k: f.read_text() for k, f in CLIENTS.items()}
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        clients(folder, template, sources)
        counts = model(folder, template, sources["model"])
    if template != TEMPLATE.read_text() or sources != {k: f.read_text() for k, f in CLIENTS.items()}:
        raise ValueError("changed cyclic sources")
    print(json.dumps(dict(proved=False, source=sha256(template.encode()).hexdigest(),
                          loom={"publication": counts[0], "retirement": counts[1], "rejected_mutations": 4},
                          rust_address_sanitizer=["original", "generated"], rattle_repetitions=5,
                          drops_per_threaded_run=50, rust_storage_bytes=128, rust_storage_alignment=64),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
