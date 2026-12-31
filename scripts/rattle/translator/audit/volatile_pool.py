"""Exercise the captured Rayon core and its original volatile slot algorithm."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import application
from native_release import compiler
from pool import CLIENT, EXPECTED
import research
from volatile_object import check_archive, check_bindings
from verified import WORKSPACE, package, tree_hash

QUEUE = "crossbeam_deque"
CORE = "rayon_core"
GRAPH = {"crossbeam_utils": [], "crossbeam_epoch": ["crossbeam_utils"],
         QUEUE: ["crossbeam_epoch", "crossbeam_utils"], CORE: [QUEUE, "crossbeam_utils"]}
FEATURES = {"crossbeam_utils": ["default", "std"], "crossbeam_epoch": ["alloc", "std"],
            QUEUE: ["default", "std"], CORE: []}
READ = "bald_volatile_pair_read"
WRITE = "bald_volatile_pair_write"
TRANSFER = bytes.fromhex("488b06488b4e0848890748894f08c3")


def check_projection(provider, consumer, family, payload):
    methods = family["methods"]
    calls = payload["calls"]
    operations = [(s["owner"].split("::")[-1], s["replacement"]) for s in provider["sites"]]
    effects = Counter()
    for name, count in calls.items():
        if name not in methods or type(count) is not int or count < 1:
            raise ValueError("unexpected volatile method")
        effects[name.split("::")[-1]] += count
    if (family["rule"] != "closed volatile access family" or payload["rule"] != "closed volatile payload"
            or family["qualified_mir"] != ["library", "test"] or payload["qualified_mir"] != ["library", "test"]
            or len(methods) != 13 or methods != provider["methods"] or family["volatile_sites"] != 2
            or sorted(operations) != [(f, f"::rt_volatile::{f}_volatile") for f in ["read", "write"]]
            or any(s["owner"] not in methods for s in provider["sites"])
            or effects != Counter(steal=2, pop=1, push=2)
            or consumer["calls"] != calls or consumer["provider"] != QUEUE or payload["provider"] != QUEUE
            or payload["payload"] != "rayon_core::job::JobRef" or consumer["payload"] != payload["payload"]
            or payload["rust_fields"] != ["pointer:8:data", "execute_fn:0:function"]
            or consumer["rust_fields"] != payload["rust_fields"] or provider["classification"] != "foreign"
            or consumer["classification"] != "experimental"
            or any(e["scope"] != "selected application only" for e in (provider, consumer, family, payload))):
        raise ValueError("changed application payload, volatile transfers or call graph")


def check_native(native, folder, version):
    check_archive(native, folder, version, "volatile", (READ, WRITE))
    code = sha256(TRANSFER).hexdigest()
    for name in (READ, WRITE):
        memory = native["symbols"][name]["llvm_memory"].splitlines()
        transfers = [line for line in memory if "volatile" in line]
        wanted = (["%0 = load volatile i128, ptr %slot, align 8"] if name == READ else
                  ["store volatile ptr %_4.0, ptr %slot, align 8", "store volatile ptr %_4.1, ptr %1, align 8"])
        if native["symbols"][name]["code_sha256"] != code or transfers != wanted:
            raise ValueError(f"changed volatile operation {name}")


def inputs(run):
    return check_inputs(*application.survey(run, GRAPH))


def check_inputs(manifest, read, entries, expected):
    labels, label, archive = check_dependencies(read, entries, manifest["tools"]["rustc"])
    expected = {k: expected[k] for k in GRAPH}
    return manifest["status"], labels, expected, label, archive, CLIENT.read_bytes()


def check_dependencies(read, entries, rustc):
    """Verify the concrete queue and native archive in a larger application."""
    entries = {k: entries[k] for k in GRAPH}
    labels = {k: e["label"] for k, e in entries.items()}
    report = read("report.json")["libraries"]
    if {k: e["features"] for k, e in entries.items()} != FEATURES:
        raise ValueError("review the changed scheduler feature set")
    provider, = [e for e in entries[QUEUE]["transformations"] if e.get("rule") == "volatile pointer pair transfers"]
    consumer, = [e for e in entries[CORE]["transformations"] if e.get("rule") == "volatile payload layout"]
    check_projection(provider, consumer, report[QUEUE]["layout"], report[CORE]["layout"])
    label = provider["library"]
    helper = package(label, "rt_volatile")
    native = json.loads((helper / "native.json").read_bytes())
    queue = package(labels[QUEUE], QUEUE)
    if (native != provider["archive"] or provider != json.loads((queue / "volatile-dependency.json").read_bytes())
            or read("volatile-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}):
        raise ValueError("unaccounted native input")
    check_native(native, helper, rustc)
    for unit, dependencies in GRAPH.items():
        build = (package(labels[unit], unit) / "BUILD.bazel").read_text()
        required = [labels[name] for name in dependencies]
        if unit == QUEUE:
            required.append(label)
        if not all(build.count(f'"{dep}"') == 1 for dep in required):
            raise ValueError(f"changed build edge for {unit}")
    return labels, label, native["sha256"]


def exercise(program):
    result = subprocess.run([program], stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
    if result.returncode or result.stderr or result.stdout != EXPECTED:
        raise RuntimeError(f"worker pool checks failed: {result!r}")


def check_linked(image, sections, symbols):
    _check_bindings(image, sections, symbols, adapters=True)


def check_unused_bindings(image, sections, symbols):
    """In a sequential client the two call adapters must be absent."""
    _check_bindings(image, sections, symbols, adapters=False)


def _check_bindings(image, sections, symbols, *, adapters):
    check_bindings(image, sections, symbols, "rt_volatile", {READ: TRANSFER, WRITE: TRANSFER}, adapters=adapters)


def check_proof(helper, diagnostic):
    actions = research.failures(diagnostic)
    target = helper + ":rt_volatile"
    expected = Counter({f"error: a proved function uses `rt_volatile::{f}`, which is foreign and unsafe":
                        len(actions) for f in (READ, WRITE)})
    errors = Counter(line for line in diagnostic.splitlines() if line.startswith("error:"))
    if (target not in actions or set(actions) - {target, target + ".tests"}
            or any(a["errors"] != 2 for a in actions.values()) or errors != expected):
        raise RuntimeError("unexpected proof failure\n" + diagnostic[-2250:])


def run_clients(labels, expected, helper, src):
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="volatile_") as folder):
        reference = Path(tmp) / "original"
        flags = compiler(["bald-rayon-core"], [CORE], expected=expected)
        subprocess.run([*flags, "-", "-o", reference], input=src, check=True)
        result = research.bazel(helper, check=False)
        if not result.returncode:
            raise RuntimeError("review successful dependency proof before attempting the client")
        check_proof(helper, result.stderr)
        stage = Path(folder)
        path = research.trial(stage, "workers", src, [labels[CORE]], result.stderr,
                              tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        check_linked(path.read_bytes(), *(subprocess.check_output(["objdump", flag, path], text=True)
                                          for flag in ["-h", "-t"]))
        for _ in range(2):
            exercise(reference)
            exercise(path)


def compare(run):
    snapshot = inputs(run)
    status, labels, expected, helper, archive, src = snapshot
    run_clients(labels, expected, helper, src)
    if inputs(run) != snapshot:
        raise RuntimeError("application inputs changed during comparison")
    print(json.dumps(dict(run=run.name, linker_status=status, labels=labels, workers=[1, 2, 4],
                          jobs_per_pool=4096, repetitions=2, archive=archive,
                          client_sha256=sha256(src).hexdigest(), execution="UNPROVED",
                          client_verdict_attempted=False, blocked_by=helper, race_freedom="unestablished")))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
