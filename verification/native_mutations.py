"""Run the same Rust probe against the original source and single-site edits."""
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def compiler(crate, names, extra=()):
    command = ["cargo", "build", "--locked", "--lib", "-p", crate, "--message-format=json-render-diagnostics"]
    for package in extra:
        command.extend(["-p", package])
    events = subprocess.check_output(command, cwd=ROOT, text=True)
    outputs = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts(names, consumer=crate.replace("-", "_"), events=outputs)
    flags = ["rustc", "--edition=2024", "-Aunused", "-Cstrip=debuginfo",
             *(f"-Ldependency={p}" for p in sorted(deps))]
    for name, path in libs.items():
        flags.extend(["--extern", f"{name}={path}"])
    return flags


def compare(flags, source, edits, expected, *, render=lambda body: body, select=lambda output: output):
    """Compile failures, crashes and timeouts are never successful negative controls."""
    with tempfile.TemporaryDirectory() as scratch:
        src, exe = Path(scratch) / "probe.rs", Path(scratch) / "probe"

        def run(body):
            src.write_text(render(body))
            subprocess.run([*flags, src, "-o", exe], check=True)
            return select(subprocess.check_output([exe], timeout=30))

        actual = run(source)
        if actual != expected:
            raise ValueError(f"probe mismatch {expected[:200]!r} != {actual[:200]!r}")
        for before, after in edits:
            if source.count(before) != 1:
                raise ValueError(f"review mutation site {before}")
            if run(source.replace(before, after)) == expected:
                raise ValueError(f"undetected mutation {before}")
    print(f"Checked the Rust probe and rejected {len(edits)} compiled mutations")
