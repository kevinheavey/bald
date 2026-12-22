"""Compare the binding contract against Rust and reject seven native mutations."""
import json
import subprocess
import tempfile
from pathlib import Path

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "crates/bald-resolve-binding/src/lib.rs"
MUTATIONS = [
    ("binding == STB_WEAK", "binding != STB_WEAK"),
    ("if rank > g.rank || earlier_weak", "if rank < g.rank || earlier_weak"),
    ("if rank > g.rank || earlier_weak", "if rank > g.rank || (earlier_weak && extracted)"),
    ("(!allow_multiple_def).then_some", "allow_multiple_def.then_some"),
    ("Collision { previous_unique }", "Collision { previous_unique: !previous_unique }"),
    ("g.rank = rank;", "g.rank = RANK_WEAK;"),
    ("g.rank = if weak || unique", "g.rank = if !weak || unique"),
]


def controls(directory):
    messages = subprocess.check_output(
        ["cargo", "build", "--locked", "-p", "bald-resolve-binding", "--lib",
         "--message-format=json-render-diagnostics"], cwd=HERE.parent, text=True
    )
    outputs = [e for e in map(json.loads, messages.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts({"bald_resolve_binding", "bald_resolve_types", "bald_resolve_shard_state",
                            "bald_input_types", "bald_elf_types", "bald_arithmetic"}, events=outputs)
    binder = libs.pop("bald_resolve_binding")
    flags = ["rustc", "--edition=2024", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, path in libs.items():
        flags.extend(["--extern", f"{name}={path}"])

    def native(lib):
        exe = directory / "probe"
        probe = HERE / "link_binding_probe.rs"
        subprocess.run([*flags, "--extern", f"binder={lib}", probe, "-o", exe], check=True)
        rows = subprocess.check_output([exe], text=True, timeout=10).splitlines()
        if len(rows) != 192:
            raise ValueError("wrong number of native binding transitions")
        return rows

    expected = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "LinkBindingProbe.lean"], text=True
    ).splitlines()
    for i, (rust, model) in enumerate(zip(native(binder), expected, strict=True)):
        if rust != model:
            raise ValueError(f"binding transition {i}: Rust {rust}, contract {model}")

    lib = directory / "libbinding.rlib"
    src = directory / "binding.rs"
    body = SRC.read_text()
    for before, after in MUTATIONS:
        if body.count(before) != 1:
            raise ValueError(f"no unique binding mutation site: {before}")
        src.write_text(body.replace(before, after))
        subprocess.run([*flags, "--crate-type=rlib", "-o", lib, src], check=True)
        if native(lib) == expected:
            raise ValueError(f"ineffective binding mutation: {after}")
    print(f"Matched 192 Rust binding transitions and rejected {len(MUTATIONS)} native mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="binding-") as temp:
        controls(Path(temp))
