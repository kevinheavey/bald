"""Check a native client against the actual exported ELF and section-policy functions."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from measure import digest, measure
from native_release import compiler
from research import bazel
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

CLIENT = ROOT / "audit/exports/client.rs"
EXPECTED = {
    "bald-elf-hash": ["elf_hash", "gnu_hash", "elf_hash_cstr", "gnu_hash_cstr"],
    "bald-gnu-default-order": ["default_order", "nonalloc_tie"],
    "bald-gnu-section-policy": ["name_flags", "array_type"],
}
SONAME = "libcalls.so"
SCALARS = {"bool": "_Bool", **{f"u{n}": f"uint{n}_t" for n in (8, 16, 32, 64)}}


def events(lines, expected, *, single_process=False):
    """The diagnostic library emits one observation per operation and process."""
    seen = set()
    pids = set()
    for line in lines:
        match = re.fullmatch(r"([a-z_]+) ([1-9]\d*)", line)
        if not match or match[1] not in expected or match.groups() in seen:
            raise ValueError(("unexpected call observation", line))
        seen.add(match.groups())
        pids.add(match[2])
    if single_process and len(pids) != 1:
        raise ValueError("expected observations from exactly one producer process")
    return {name for name, _ in seen}


def operations(selected):
    run = Path(selected["run"])
    data = json.loads((run / "exports.json").read_bytes())
    table = signatures(run, data["dependencies"])
    names = {symbol: value[0] for symbol, value in table.items()}
    if sorted(names) != selected["producer"]["symbols"] or len(set(names.values())) != len(names):
        raise ValueError("unmatched or duplicate operation names")
    return names


def signatures(run, graph):
    """Review the allowed wire types independently of the generator."""
    data = json.loads((run / "exports.json").read_bytes())
    signatures = {}
    for key, info in data["entry_points"].items():
        lib, name = key.split("::")
        extra, ret = {
            "default_order": (["u64", "u32"], "u16"), "nonalloc_tie": ([], "u8"),
            "array_type": (["u32"], "u32"), "name_flags": (["bool", "bool"], "u64"),
        }.get(name, ([], "u32"))
        arguments = ["p0: *const u8", "n0: usize"] + [f"a{i}: {ty}" for i, ty in enumerate(extra, 1)]
        abi = f"({', '.join(arguments)}) -> {ret}"
        expected = f"fn({', '.join(['&[u8]', *extra])}) -> {ret}"
        digest = sha256(f"v1\0{graph[lib]}\0{key}\0{abi}".encode()).hexdigest()
        symbol = f"rt_{lib}_{name}_{digest[:32]}"
        if info["symbol"] != symbol or info["wire"] != abi or info["rust"] != expected:
            raise ValueError(f"unreviewed caller signature {key}")
        signatures[symbol] = (name, [SCALARS[t] for t in extra], SCALARS[ret])
    return signatures


def overlay(data):
    report = data["overlay"]
    home = package(report["label"], "rt_owners")
    if set(report["owners"]) != EXPECTED.keys():
        raise ValueError("unexpected owner set")
    result = {}
    for name, record in report["owners"].items():
        file = home / (name.replace("-", "_") + ".rs")
        if file.name != record["file"] or digest(file) != record["sha256"]:
            raise ValueError(f"changed owner for {name}")
        result[name] = file
    if set(home.iterdir()) != set(result.values()):
        raise ValueError("unexpected owner files")
    return result


def validated(run):
    run = run.resolve(strict=True)
    invocation = json.loads((run / "invocation.json").read_bytes())
    args = invocation["args"]
    requested = {f"{k}::{item}" for k, items in EXPECTED.items() for item in items}
    files = invocation["sha256"]
    if (invocation["id"] != run.name or invocation["status"] != "succeeded"
            or args[0] != "export" or args[-1] != "--release" or set(args[1:-1]) != requested
            or len(args) != 2 + len(requested)
            or not {"exports.json", "exports-probe.json", "probes.json", "plan.json", "cargo-units.json"} <= files.keys()):
        raise ValueError(f"expected the release exports at {run}")
    for file, stamp in files.items():
        if Path(file).name != file or digest(run / file) != stamp:
            raise ValueError("modified invocation evidence")

    def read(name):
        return json.loads((run / (name + ".json")).read_bytes())

    data, probe, plan, checks = map(read, ["exports", "exports-probe", "plan", "probes"])
    export = package(data["label"], "rt_exports")
    info = data["entry_points"]
    if (data["target"] != TARGET or set(data["roots"]) != EXPECTED.keys()
            or set(info) != {item.replace("-", "_") for item in requested}
            or probe != {"label": data["label"], "status": {"stage": "passed MIR"}}
            or set(plan["packages"]) != set(checks) or plan["action"] != "export"):
        raise ValueError("incorrect producer or entry points")
    symbols = {e["symbol"] for e in info.values()}
    if len(symbols) != len(requested) or not all(re.fullmatch("rt_[a-z0-9_]+_[a-f0-9]{32}", s) for s in symbols):
        raise ValueError("ambiguous symbol assignments")
    overlay(data)
    if set(signatures(run, data["dependencies"])) != symbols or data["trees_sha256"].keys() != checks.keys():
        raise ValueError("unexpected closure")
    units = {}
    for u in read("cargo-units")["units"]:
        if u["target"]["kind"] == ["lib"] and u["platform"] == TARGET:
            key = u["target"]["name"]
            if key in units:
                raise ValueError("multiple source libraries")
            units[key] = u
    if units.keys() != data["dependencies"].keys() or len(units) != len(checks):
        raise ValueError("wrong Cargo library closure")
    expected = {}
    for k, p in plan["packages"].items():
        ident = k.replace("-", "_")
        u = units[ident]
        src = Path(u["target"]["src_path"])
        generated = package(p["label"], ident)
        original_hash = tree_hash(src.parent)
        if (p["classification"] != "identity" or p["features"] != u["features"] or p["label"] != data["dependencies"][ident]
                or p["package_id"] != u["pkg_id"] or p["cargo_profile"]["name"] != "release"
                or checks[k]["stage"] != "passed MIR" or original_hash != tree_hash(generated / "src")
                or data["trees_sha256"][k] != original_hash
                or (k in EXPECTED and digest(src) != data["source_sha256"][k])):
            raise ValueError(f"unexpected release input {k}")
        expected[ident] = dict(features=u["features"], package_id=u["pkg_id"], original_sha256=original_hash)
    return data["label"], export, symbols, expected


def controls(work, export, units):
    args = compiler(list(EXPECTED), [k.replace("-", "_") for k in EXPECTED], expected=units)
    for name in ("direct", "control", "rattle"):
        (work / name).mkdir()
    shutil.copyfile(export / "caller.rs", work / "calls.rs")
    shutil.copyfile(CLIENT, work / "main.rs")
    subprocess.run([*args, "main.rs", "-o", "direct/client"], cwd=work, check=True)
    subprocess.run([*args, "--crate-type=cdylib", export / "control.rs", "-o", work / "control" / SONAME],
                   cwd=work, check=True)
    # One caller binary, linked once. Only its sibling shared library differs.
    base = [*args[:args.index("-L")], "main.rs", "--cfg", "exported"]
    subprocess.run([*base, "-Lnative=control", "-ldylib=calls",
                    "-Clink-arg=-Wl,-rpath,$ORIGIN", "-o", "control/client"], cwd=work, check=True)
    shutil.copy2(work / "control/client", work / "rattle/client")
    return base


def visible(image, defined):
    flag = "--defined-only" if defined else "--undefined-only"
    out = subprocess.check_output(["nm", "-D", flag, image], text=True)
    return {line.split()[-1] for line in out.splitlines() if line.split() and line.split()[-1].startswith("rt_")}


def check_reference(work, symbols):
    reference = subprocess.check_output([work / "direct/client"], timeout=60)
    control = subprocess.check_output([work / "control/client"], timeout=60)
    if (len(reference) % 31 or len(reference) < 25000 * 31 or reference != control
            or visible(work / "control" / SONAME, True) != symbols or visible(work / "control/client", False) != symbols):
        raise ValueError("native control failed")
    print("Rust control", len(reference) // 31, "records", sha256(reference).hexdigest(), flush=True)
    return reference


def produce(work, label, symbols):
    strict = bazel(label, check=False)
    directory = WORKSPACE / "bazel-bin" / label[2:]
    proof = {}
    if strict.returncode:
        errors = [line for line in strict.stderr.splitlines()
                  if line.startswith("ERROR:") and line != "ERROR: Build did NOT complete successfully"]
        counts = re.findall(r"^found (\d+) errors?$", strict.stderr, re.M)
        if not counts or not errors or any("Checking the theorem of " not in line for line in errors):
            raise RuntimeError(strict.stderr)
        print(*errors, *counts, sep="\n", flush=True)
        proof = {"producer_theorem": False, "failed_actions": errors, "proof_errors": counts}
    else:
        files = [directory / ("rt_exports." + ext) for ext in ("theorem", "contracts", "typing")]
        if any(f.stat().st_size == 0 for f in files):
            raise ValueError("missing producer theory")
        proof = {"producer_theorem": True, "artifacts": {f.name: digest(f) for f in files}}
    # rattle_join always emits an unproved image, even when the library's
    # own contracts hold. Never count it as a proved executable.
    result = bazel(label + ":shared", check=False)
    if result.returncode:
        raise RuntimeError(result.stderr)
    artifact = directory / "shared"
    if digest(artifact) != digest(directory / "shared.unproved"):
        raise ValueError("missing unproved output marker")
    dst = work / "rattle" / SONAME
    shutil.copy2(artifact, dst)
    if visible(dst, True) != symbols:
        raise ValueError("Rattle and native exports differ")
    return dict(**proof, image="unproved", sha256=digest(dst))


def loaded(directory):
    lines = subprocess.check_output(["ldd", directory / "client"], text=True).splitlines()
    matches = [line.split()[2] for line in lines if line.strip().startswith(SONAME + " => ")]
    if len(matches) != 1 or Path(matches[0]).resolve() != directory / SONAME:
        raise ValueError(f"unexpected dynamic resolution in {directory}: {lines}")
    return digest(directory / SONAME)


def prepare(work, run):
    label, export, symbols, units = validated(run)
    start = (digest(CLIENT), digest(run / "invocation.json"))
    controls(work, export, units)
    reference = check_reference(work, symbols)
    proof = produce(work, label, symbols)
    if validated(run) != (label, export, symbols, units) or start != (digest(CLIENT), digest(run / "invocation.json")):
        raise ValueError("changed build inputs")
    programs = {k: work / k / "client" for k in ("direct", "control", "rattle")}
    if digest(programs["control"]) != digest(programs["rattle"]):
        raise ValueError("inconsistent ABI consumers")
    libs = {k: loaded(work / k) for k in ("control", "rattle")}
    if libs["rattle"] != proof["sha256"] or libs["control"] == libs["rattle"]:
        raise ValueError("wrong implementation loaded")
    for _ in range(2):
        for name, program in programs.items():
            sample = subprocess.run([program], capture_output=True, timeout=60)
            if sample.returncode or sample.stderr or sample.stdout != reference:
                offset = next((i for i, pair in enumerate(zip(reference, sample.stdout)) if pair[0] != pair[1]),
                              min(len(reference), len(sample.stdout)))
                raise ValueError((name, sample.returncode, sample.stderr[:1024], "first different record", offset // 31))
    report = dict(**proof, symbols=sorted(symbols), records=len(reference) // 31, repetitions=2,
                  reference_sha256=sha256(reference).hexdigest(), libraries=libs)
    print(json.dumps(report), flush=True)
    return programs, libs, report


def main(run):
    if os.getenv("LD_PRELOAD"):
        raise ValueError("export comparison requires an ordinary loader")
    with tempfile.TemporaryDirectory(prefix="exports_") as temp:
        work = Path(temp).resolve()
        programs, libs, _ = prepare(work, run)
        for case in ["short", "block", "long", "order"]:
            expected = subprocess.check_output([programs["direct"], case])
            measure(programs, expected, args=[case])
        if {k: loaded(work / k) for k in libs} != libs:
            raise ValueError("implementation changed during timing")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
