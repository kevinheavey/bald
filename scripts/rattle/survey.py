"""Measure source exposure and run a conservative dependency-ordered Rattle survey."""

import collections
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import tempfile
import tomllib

P = pathlib.Path
root = P(__file__).resolve().parents[2]
rattle = P(os.getenv("RATTLE_ROOT", "/workspace/rattle/rattle"))
libs = ["core", "os", "access", "heap", "global", "alloc", "std"]
base = [rattle / f"bazel-bin/library/{s}/{s}.rti" for s in libs]
for interface in base:
    for required in (interface, interface.with_suffix(".rtc")):
        if not required.is_file():
            raise FileNotFoundError(required)
patterns = {
    "unsafe": r"\bunsafe\s+(?:\{|fn|impl|trait|extern)",
    "arch": r"\b(?:arch::|asm!|global_asm!|target_feature\b)",
    "mapping": r"\b(?:mmap|mprotect|memmap2|MmapMut|Mmap)\b",
    "parallel": r"\b(?:rayon|bald_par|par_iter|into_par_iter)\b",
    "foreign": r'extern\s+"(?:C|system)',
    "packed": r"\brepr\([^)]*packed",
    "includes": r"\binclude(?:_bytes)?!",
    "process": r"\bCommand::new\(",
    "cfg": r"\bcfg(?:_attr)?[!(]",
}
rows = {}
for path in sorted(root.glob("crates/*/Cargo.toml")):
    d = tomllib.loads(path.read_text())
    name = d["package"]["name"]
    deps = set()
    for table in [d, *d.get("target", {}).values()]:
        for key, v in table.get("dependencies", {}).items():
            deps.add(v.get("package", key) if isinstance(v, dict) else key)
    files = sorted((path.parent / "src").rglob("*.rs"))
    src = "".join(p.read_text() for p in files)
    rows[name] = {
        "folder": path.parent.name,
        "lines": len(src.splitlines()),
        "files": len(files),
        "bytes": len(src.encode()),
        "deps": sorted(deps),
        "build": (path.parent / "build.rs").exists(),
        "features": bool(d.get("features")),
        "flags": [k for k, v in patterns.items() if re.search(v, src)],
        "lib": (path.parent / "src/lib.rs").exists(),
    }
with tempfile.TemporaryDirectory() as tmp:
    out = P(tmp)
    order = []

    def probe(name):
        row = rows[name]
        reach = set(row["deps"])
        inputs = list(base)
        for dep in reversed(order):
            if dep in reach:
                reach.update(rows[dep]["deps"])
        inputs.extend(out / (dep + ".rti") for dep in order if dep in reach)
        for step, ext in [("interface", "rti"), ("mir", "mir")]:
            cmd = [
                rattle / "build/rattle",
                step,
                "--crate-name",
                name.replace("-", "_"),
                "--output",
                out / (name + "." + ext),
                "--library-crates",
                ",".join(libs),
                "--threads",
                "1",
            ]
            if step == "interface":
                cmd += ["--codegen-output", out / (name + ".rtc")]
            for p in inputs:
                cmd += ["--interface", p, "--codegen-interface", p.with_suffix(".rtc")]
            cmd.append(root / "crates" / row["folder"] / "src/lib.rs")
            try:
                proc = subprocess.run(
                    cmd, check=False, capture_output=True, text=True, timeout=60
                )
            except subprocess.TimeoutExpired:
                row["status"] = "timeout"
                return
            if proc.returncode:
                row.update(
                    status=step + " failed", error=(proc.stderr + proc.stdout)[:750]
                )
                return
        row["status"] = "passed MIR"

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        while True:
            ready = [
                n
                for n, r in rows.items()
                if r["lib"]
                and not r["build"]
                and "status" not in r
                and all(
                    rows.get(k, {}).get("status") == "passed MIR" for k in r["deps"]
                )
            ]
            if not ready:
                break
            print("probing", len(ready), flush=True)
            list(pool.map(probe, ready))
            order.extend(n for n in ready if rows[n]["status"] == "passed MIR")
            print(collections.Counter(rows[n]["status"] for n in ready), flush=True)
            P("survey.json").write_text(json.dumps(rows, indent=2))
