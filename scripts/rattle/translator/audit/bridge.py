"""Bind an import review to its implementation, native artifacts and verdict."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

from measure import digest

from verified import ROOT, TARGET, WORKSPACE, tree_hash

REPO = ROOT.parents[2]


def checksum(record):
    return sha256(json.dumps(record, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inventory(objects):
    # Source hashes are portable between checkouts. Also record the actual
    # binary inputs to each rustc call in the per-build evidence.
    rows = []
    for path, meta in objects.items():
        manifest = Path(meta["manifest_path"])
        script = manifest.with_name("build.rs")
        package = meta["package_id"]
        if package.startswith("path+"):
            package = str(manifest.parent.relative_to(REPO))
        rows.append([package, meta["target"]["name"], sorted(meta["features"]), meta["profile"],
                     digest(manifest), digest(script) if script.exists() else None,
                     tree_hash(Path(meta["target"]["src_path"]).parent)])
    return checksum(sorted(rows, key=lambda row: json.dumps(row, sort_keys=True)))


def prepare(case, root, release, producer=None):
    shim = root / "bridge.rs"
    host = root / "host.rs"
    shutil.copyfile(case / "bridge.rs", shim)
    if not host.exists() and (case / "host.rs").is_file():
        shutil.copyfile(case / "host.rs", host)
    cmd = [ROOT / "run", "bridge", shim]
    if producer is not None:
        cmd.append(producer)
    imports = json.loads(subprocess.check_output(cmd, cwd=ROOT))
    if imports["sha256"] != digest(shim):
        raise ValueError("changed bridge source")
    if "adapter" in imports:
        adapter = imports["adapter"]
        if "blocked" in adapter or producer is not None or host.exists():
            raise ValueError("automatic native adapter unavailable or conflicts with host", adapter.get("blocked"))
        shim.write_text(adapter["shim"])
        host.write_text(adapter["host"])
        if digest(shim) != adapter["shim_sha256"]:
            raise ValueError("changed generated shim")
        n = adapter["native"]
    else:
        n = imports["native"]
    if (n["host_sha256"] != digest(host) or n["target"] != TARGET or n["library"] != "host"):
        raise ValueError("unexpected native bridge inputs")
    if producer is not None:
        pair = imports["pairs"]
        if (digest(producer) != pair["source_sha256"]
                or sha256(pair["shim"].encode()).hexdigest() != imports["generated_shim_sha256"]):
            raise ValueError("changed pair bridge inputs")
        shim.write_text(pair["shim"])
        producer.write_text(pair["module"])
    args, _, objects = release
    template = case / "client.bazel"
    review = {
        "target": TARGET, "imports": sorted(imports["requires_review"]),
        "host_sha256": digest(host), "shim_sha256": digest(shim),
        "client_sha256": digest(case / "main.rt"), "build_sha256": digest(template),
        "cargo_sources": inventory(objects), "cargo_lock": digest(REPO / "Cargo.lock"),
        "abi_and_contracts": checksum(imports),
    }
    expected = case / "review.json"
    if not expected.exists() or json.loads(expected.read_text()) != review:
        raise ValueError("native boundary needs review\n" + json.dumps(review, indent=2, sort_keys=True))
    host.write_text(host.read_text() + "\n" + n["host_checks"])
    shim.write_text(shim.read_text() + "\n" + n["shim_checks"])
    lib = root / "libhost.so"
    before = {p: digest(p) for p in [*objects, host, shim]}
    subprocess.run([*args, "--crate-type=cdylib", "--remap-path-prefix", f"{root}=/native",
                    "--emit=link,dep-info=host.d", "host.rs", "-o", lib.name], cwd=root, check=True)
    if before != {p: digest(p) for p in before} or inventory(objects) != review["cargo_sources"]:
        raise ValueError("native implementation changed while compiling")
    if any(line.split(": ", 1)[1] != "host.rs" for line in (root / "host.d").read_text().splitlines()
           if ": " in line):
        raise ValueError("additional native source files need review")
    exports = subprocess.check_output(["nm", "-D", "--defined-only", "-P", lib], text=True)
    if sorted(line.split()[0] for line in exports.splitlines()) != sorted(n["signatures"]):
        raise ValueError("changed native exports\n" + exports)
    records = {"review": review, "native": n, "rustc": subprocess.check_output(["rustc", "-vV"], text=True),
               "binary": digest(lib), "libraries": {str(path): before[path] for path in objects}}
    info = root / "native.json"
    info.write_text(json.dumps(records, indent=2, sort_keys=True))
    (root / "inputs.sha256").write_text("".join(f"{digest(p)}  {p.name}\n" for p in [host, shim, lib, info]))
    (root / "BUILD.bazel").write_text('load("//bazel:rules.bzl", "rattle_binary")\n' + n["bazel"]
                                     + "\n" + template.read_text())
    print("native sources", review["cargo_sources"], "implementation", digest(lib),
          "signatures", sorted(n["signatures"]), flush=True)
    return '#![dialect(Rust)]\n#![targets("x86_64-linux")]\n\n' + imports["declarations"]


def verify(root, name):
    meta = json.loads((root / "native.json").read_bytes())
    if meta["native"]["callbacks"]:
        raise ValueError("callbacks are outside the stock Rattle verdict")
    subprocess.run(["bazel", "build", "--jobs=2", f"//{root.name}:{name}"], cwd=WORKSPACE, check=True)
    exe = WORKSPACE / "bazel-bin" / root.name / name
    text = exe.with_suffix(".verdict.axioms").read_text()
    names = re.findall(r"^axiom " + re.escape(name) + r"::(.+), of the symbol `rattle_shim_.*`$", text, re.M)
    if (sorted(names) != meta["review"]["imports"] or len(re.findall(r"^axiom ", text, re.M)) != len(names)
            or not exe.with_suffix(".verdict").is_file()
            or digest(exe.parent / "checked/libhost.so") != meta["binary"]):
        raise ValueError("unexpected native image or assumptions\n" + text[:1600])
    print("conditional verdict", name, sorted(names), flush=True)
    return exe


def refuse_drift(root):
    # Keep the manifest fixed and change an implementation without touching
    # its ABI. Require a failure of the generated input check itself.
    for file in ["host.rs", "bridge.rs", "libhost.so", "native.json"]:
        path = root / file
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        try:
            run = subprocess.run(["bazel", "build", "--jobs=2", "--verbose_failures", f"//{root.name}:host_checked"],
                                 cwd=WORKSPACE, text=True, capture_output=True)
            if not run.returncode or "sha256sum" not in run.stderr or "host_checked" not in run.stderr:
                raise RuntimeError(f"drift control failed for {file}\n{run.stderr}")
        finally:
            path.write_bytes(original)
        print("rejected changed", file)
