"""Compare production COMDAT decisions with Lean and reject four native mutations."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / "crates/bald-resolve-comdat/src"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def dependencies():
    events = subprocess.check_output(
        ["cargo", "build", "--locked", "--lib", "-p", "bald-resolve-comdat",
         "--message-format=json-render-diagnostics"], cwd=ROOT, text=True
    )
    outputs = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    # The mutations are compiled from the crate's source, so they need all that it depends on.
    manifest = tomllib.loads((SRC.parent / "Cargo.toml").read_text())
    required = {name.replace("-", "_") for name in manifest["dependencies"]}
    required |= {"bald_resolve_comdat", "bald_input_relocations"}
    libs, paths = artifacts(required, consumer="bald_resolve_comdat", events=outputs)
    flags = ["rustc", "--edition=2024", *(f"-Ldependency={d}" for d in sorted(paths))]
    lib = libs.pop("bald_resolve_comdat")
    for name, path in libs.items():
        flags.extend(["--extern", f"{name}={path}"])
    return flags, lib


def native(directory, flags, lib):
    exe = directory / "probe"
    src = Path(__file__).resolve().with_name("link_comdat_probe.rs")
    subprocess.run([*flags, "--extern", f"comdat={lib}", src, "-o", exe], check=True, cwd=ROOT)
    rows = subprocess.check_output([exe], text=True, timeout=30).splitlines()
    check(len(rows) == 2 * 2 * 6**4, "wrong number of native masks")
    return rows


def controls(directory, flags, lib):
    expected = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "LinkComdatProbe.lean"], text=True
    ).splitlines()
    expected = [mask for mask in expected for _ in range(2)]
    for i, (model, rust) in enumerate(zip(expected, native(directory, flags, lib), strict=True)):
        check(model == rust, f"COMDAT case {i} disagrees. Lean {model}, Rust {rust}")
    src = directory / "lib.rs"
    lib = directory / "libbald_resolve_comdat.rlib"
    baseline = (SRC / "lib.rs").read_text()
    for before, after in [
        ("mask[index] = true;", "mask[index] = false;"),
        ("if g.comdat && seen", "if !g.comdat && seen"),
        ("elen == len", "elen != len"),
        ("if lost {", "if !lost {"),
    ]:
        code = baseline
        if before == "elen == len":
            # Give the mutation a local copy of the production comparator.
            original = (ROOT / "crates/bald-resolve-types/src/lib.rs").read_text()
            predicate = re.search(r"^pub fn same_name\(.*?^\}", original, re.M | re.S)[0]
            check(predicate.count(before) == 1, before)
            code = code.replace("{NSHARDS, same_name}", "NSHARDS") + "\n" + predicate.replace(before, after)
        else:
            check(baseline.count(before) == 1, before)
            code = baseline.replace(before, after)
        src.write_text(code)
        subprocess.run(
            [
                *flags,
                "--crate-name",
                "bald_resolve_comdat",
                "--crate-type=rlib",
                "-o", lib,
                src,
            ],
            check=True,
            cwd=ROOT,
        )
        actual = native(directory, flags, lib)
        check(expected != actual, f"ineffective mutation {after}")
    print(f"Matched {len(expected)} production COMDAT masks or refusals and rejected four Rust mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="comdat-") as directory:
        controls(Path(directory), *dependencies())
