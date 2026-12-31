"""Exercise the application versions of the three argument and error APIs.

Bind each client to the exact translated graph, compare its original Cargo
libraries and check the unsafe native inputs before separate runtime trials.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import application
import argument_access
import automatic_iterators
import diagnostic_edits as edits
from native_release import compiler
import research
from verified import ROOT, WORKSPACE, package, tree_hash
import volatile_pool as pool

ERROR = "bald-error"
META = "bald-args-package-metadata"
ARGV = "bald-native-argv"
ENV = "bald-env"
INPUT = "bald-input-file-name"
CORE = "bald-error-core"
MESSAGES = "bald-args-diagnostics"
SHARED = {**automatic_iterators.GRAPH, ENV: ["bald-par"], INPUT: []}
ABI = "bald-itanium-demangle"
AST, EXPR, PARSE, PRINT, MODERN = (f"{ABI}-{s}" for s in ("ast", "expr", "parse", "print", "modern"))
DEMANGLE = {
    "bald-demangle": [ABI, "bald-msvc-demangle", "rustc_demangle"],
    ABI: [AST, EXPR, MODERN, PRINT], AST: [], PRINT: [AST], "bald-itanium-context": [AST],
    PARSE: ["bald-itanium-context", AST, "bald-stack-work"], MODERN: [AST, PARSE, PRINT],
    EXPR: [AST, MODERN, PARSE, "bald-stack-work"], "bald-stack-work": [],
    "bald-msvc-demangle": ["bald-msvc-reader"], "bald-msvc-reader": ["bald-msvc-syntax"],
    "bald-msvc-syntax": [], "rustc_demangle": [],
}
GRAPHS = {
    ERROR: {**SHARED, "anyhow": [], CORE: ["anyhow"], ERROR: ["anyhow", ENV, CORE, INPUT]},
    META: {**SHARED, "anyhow": [], **DEMANGLE, MESSAGES: ["bald-demangle", ENV, INPUT, "bald-par"],
           META: ["anyhow", MESSAGES]},
    ARGV: {**SHARED, ARGV: [ENV, INPUT]},
}
CLIENTS = {ERROR: ("diagnostics", [ERROR, CORE]), META: ("metadata", [META, MESSAGES]),
           ARGV: ("native_argv", [ARGV])}
OUTPUT = {ERROR: b"diagnostics typed=12 chains=6 lazy=1\n",
          META: b"metadata escapes=512 malformed=8 json=17 warnings=3\n"}
WARNINGS = (b"bald: warning: --package-metadata is not valid UTF-8; ignoring\n"
            b"bald: warning: --package-metadata is not valid JSON; ignoring\n"
            b"bald: warning: --package-metadata needs an object/array; ignoring\n")


def command(read, entries):
    evidence = read("command-probe.json")
    directory = package(evidence["label"], "rt_command")
    env = package(entries[ENV]["label"], "bald_env")
    record = json.loads((env / "command-dependency.json").read_bytes())
    if (evidence["status"] != {"stage": "passed MIR"} or record["library"] != evidence["label"]
            or record["classification"] != "foreign" or record not in entries[ENV]["transformations"]):
        raise ValueError("unreviewed command dependency")
    for path, field in [("host.rs", "host_sha256"), ("src/lib.rt", "source_sha256")]:
        data = (directory / path).read_bytes()
        if (sha256(data).hexdigest() != record[field]
                or data != (ROOT / "src/command" / Path(path).name).read_bytes()):
            raise ValueError("changed command implementation")
    application.check_deps(env, [entries["bald-par"]["label"], evidence["label"]])
    return evidence["label"]


def inputs(run, root):
    graph = GRAPHS[root]
    manifest, read, entries, expected = application.survey(run, graph)
    rustc = manifest["tools"]["rustc"]
    _, helper, queue_hash = pool.check_dependencies(read, entries, rustc)
    automatic_iterators.rules(entries["rayon"], package(entries["rayon"]["label"], "rayon"))
    cmd = command(read, entries)
    labels = {k: entry["label"] for k, entry in entries.items()}
    directories = {key: package(label, key.replace("-", "_")) for key, label in labels.items()}
    folder = directories[root]
    entry = entries[root]
    user = root.replace("-", "_")
    before = Path(expected[user]["source"])
    after = folder / "src/lib.rs"
    if entry["features"] or entry["edition"] != "2024":
        raise ValueError("unexpected release API")
    for name in set(graph) & {root, INPUT, CORE, MESSAGES, "anyhow"}:
        application.check_deps(directories[name], [labels[dep] for dep in graph[name]])
    originals = {p.relative_to(before.parent): p.read_bytes() for p in before.parent.rglob("*") if p.is_file()}
    outputs = {p.relative_to(after.parent): p.read_bytes() for p in after.parent.rglob("*") if p.is_file()}
    if originals.pop(Path("lib.rs")) != before.read_bytes() or outputs.pop(Path("lib.rs")) != after.read_bytes() or originals != outputs:
        raise ValueError("changed supporting files")
    if "anyhow" in entries:
        provider = edits.check_parameters(directories["anyhow"], "anyhow", expected["anyhow"],
                                          entries["anyhow"]["transformations"])
        edits.check_provider(provider)
    transformations = entry["transformations"]
    rules = ["resolved method forwarding"]
    native = {}
    if root == ERROR:
        edits.only(entry, rules + ["type identity"] * 10)
        parameters = edits.check_parameters(folder, user, expected[user], transformations)
        edits.diagnostics(before.read_bytes(), after.read_bytes(), parameters)
    elif root == META:
        edits.only(entry, rules + ["inferred slice index"])
        edit, = [e for e in transformations if e["rule"] == "inferred slice index"]
        edits.metadata(before.read_bytes(), after.read_bytes(), edit)
    else:
        edits.only(entry, rules + ["foreign pointer load"])
        edit, = [e for e in transformations if e["rule"] == "foreign pointer load"]
        getter = argument_access.checked_source(before.read_bytes(), after.read_bytes(), edit)
        native = dict(accessor=getter, archive=argument_access.checked_archive(folder, edit, rustc))
    name, deps = CLIENTS[root]
    source = (ROOT / "fixtures/reach" / (name + ".rs")).read_bytes()
    return (dict(capture=run.name, status=manifest["status"], client=name, libraries=labels, native=native,
                 client_sha256=sha256(source).hexdigest(), command=cmd, queue=helper, queue_sha256=queue_hash),
            source, expected, deps)


def run_argv(image):
    values=(b"", b"x", b"dir/a b", "δ/链接".encode(), b"opaque/\xff\x80", b"z"*8192)
    loader=b"/lib64/ld-linux-x86-64.so.2"
    rows=[]
    for name in values:
        for direct in (True, False):
            cmd=([name, b"direct", name] if direct else
                 [loader,b"--argv0",name,os.fsencode(image),b"loader",name])
            proc=subprocess.run(cmd, executable=image if direct else loader, capture_output=True,
                                stdin=subprocess.DEVNULL, timeout=20)
            expect=f"argv bytes={len(name)} proc={str(direct).lower()}\n".encode()
            if proc.returncode or proc.stderr or proc.stdout!=expect:
                raise RuntimeError(f"argument check failed {len(name)=} {direct=} {proc.returncode=} {proc.stdout!r} {proc.stderr[:400]!r}")
            rows.append(expect)
    return rows


def exercise(root, image):
    if root == ARGV:
        return run_argv(image)
    result = subprocess.run([image], stdin=subprocess.DEVNULL, capture_output=True, timeout=20)
    if result.returncode or result.stdout != OUTPUT[root] or result.stderr != (WARNINGS if root == META else b""):
        raise RuntimeError(f"{root} comparison failed {result!r}")
    return [result.stdout, result.stderr]


def compare(run, root):
    snapshot = inputs(run, root)
    report, source, expected, deps = snapshot
    name = report["client"]
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix=name + "_", dir=WORKSPACE) as folder):
        rust = Path(tmp) / "control"
        args = compiler([root], [k.replace("-", "_") for k in deps], expected=expected)
        subprocess.run([*args, "-", "-o", rust], input=source, check=True)
        dependency = report["queue"]
        strict = research.bazel(dependency, check=False)
        if not strict.returncode:
            raise ValueError("review successful queue proof")
        pool.check_proof(dependency, strict.stderr)
        target = research.trial(Path(folder), name, source, [report["libraries"][k] for k in deps],
                                strict.stderr, tree_hash(package(dependency, "rt_volatile")),
                                checked=dependency, foreign=True)
        sections, symbols = (subprocess.check_output(["objdump", flag, target], text=True) for flag in ["-h", "-t"])
        pool.check_unused_bindings(target.read_bytes(), sections, symbols)
        if root == ARGV:
            argument_access.check_image(target, report["native"]["accessor"], sections, symbols)
        for _ in range(2):
            if exercise(root, rust) != exercise(root, target):
                raise RuntimeError("inconsistent client results")
    if inputs(run, root) != snapshot:
        raise ValueError("changed comparison inputs")
    print(json.dumps(dict(report, execution="UNPROVED", client_verdict_attempted=False, queue_exercised=False,
                          repetitions=2, launches_per_image=12 if root == ARGV else 1)), flush=True)


if __name__ == "__main__":
    for key in CLIENTS:
        compare(Path(sys.argv[1]).resolve(strict=True), key)
