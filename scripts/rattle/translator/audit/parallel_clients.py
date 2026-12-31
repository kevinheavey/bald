"""Exercise two parallel users of the captured Bald release dependencies."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import automatic_iterators
from native_release import compiler
import research
from verified import ROOT, WORKSPACE, package, tree_hash
import volatile_pool as pool

SORT = "bald-bucket-sort"
SETTLE = "bald-elf-replace-settle"
GRAPH = {**automatic_iterators.GRAPH, SORT: ["bald-par", "rayon"], SETTLE: ["bald-par", "rayon"]}
LIBRARIES = [SORT, SETTLE, "bald-par", "rayon"]
CLIENT = ROOT / "fixtures/reach/parallel_clients.rs"
WORKERS = [1, 2, 4]
EXPECTED = "".join(f"workers={w} words=262144 stable=262147 objects=256 demands=768 visits=960\n"
                   for w in WORKERS).encode()
# Fix the exact calls under test independently of the rewrite engine.
CHANGES = {
    SORT: ("forward mutable slice by reference",
           b"par.iter_mut(self.0)", b"par.into_iter(&mut *self.0)"),
    SETTLE: ("disjoint callback captures", b"|par, &k| (kept.keep)(par, k, &roots[k])",
             b"{ let __bald_callback = &*kept.keep; |par, &k| (__bald_callback)(par, k, &roots[k]) }"),
}


def check_edit(name, edits, before, after):
    rule, original, expected = CHANGES[name]
    if [e["rule"] for e in edits] != [rule, "resolved method forwarding"]:
        raise ValueError(f"review additional changes to {name}")
    change = edits[0]
    site, = change["edits"]
    start = before.find(original) + (len(b"par.") if name == SORT else 0)
    if (site["file"] != "lib.rs" or type(site["byte"]) is not int or site["byte"] != start
            or change["classification"] != "experimental"):
        raise ValueError(f"changed rewrite location for {name}")
    application.check_bodies(change)
    if name == SORT:
        route = site["route"].split("/")
        if (site["terminal"] != "rayon::iter::IntoParallelIterator::into_par_iter"
                or (site["from"], site["to"]) != ("iter_mut", "into_iter")
                or len(route) != 4 or len(set(route)) != 4
                or any(not re.fullmatch(r"DefPathHash\(Fingerprint\(\d+, \d+\)\)", part) for part in route)):
            raise ValueError("different iterator endpoint")
    elif site["field"] != "kept.keep":
        raise ValueError("different shared callback")
    exports = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
               rb"(?:pub use ::rayon::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")
    if (before.count(original) != 1 or after.count(expected) != 1
            or not re.fullmatch(re.escape(before.replace(original, expected)) + exports, after)):
        raise ValueError(f"unexpected change to the algorithm in {name}")


def inputs(run):
    manifest, read, entries, expected = application.survey(run, GRAPH)
    status, _, _, helper, archive, _ = pool.check_inputs(manifest, read, entries, expected)
    labels = {n: e["label"] for n, e in entries.items()}
    rayon = package(labels["rayon"], "rayon")
    automatic_iterators.rules(entries["rayon"], rayon)
    for name in (SORT, SETTLE):
        ident = name.replace("-", "_")
        path = package(labels[name], ident)
        before = Path(expected[ident]["source"]).read_bytes()
        after = (path / "src/lib.rs").read_bytes()
        check_edit(name, entries[name]["transformations"], before, after)
        application.check_deps(path, [labels[d] for d in GRAPH[name]])
        if entries[name]["features"] or (path / "dispatch.json").read_bytes() != (rayon / "dispatch.json").read_bytes():
            raise ValueError(f"unexpected parallel dependency for {name}")
    return status, labels, expected, helper, archive, CLIENT.read_bytes()


def exercise(exe):
    run = subprocess.run([exe], stdin=subprocess.DEVNULL, capture_output=True, timeout=180)
    if run.returncode or run.stderr or run.stdout != EXPECTED:
        raise RuntimeError(f"parallel clients failed {run!r}")


def compare(run):
    snapshot = inputs(run)
    status, labels, expected, helper, archive, source = snapshot
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="parallel_clients_", dir=WORKSPACE) as folder):
        reference = Path(tmp) / "rust"
        args = compiler([SORT, SETTLE], [n.replace("-", "_") for n in LIBRARIES], expected=expected)
        subprocess.run([*args, "-", "-o", reference], input=source, check=True)
        proof = research.bazel(helper, check=False)
        if not proof.returncode:
            raise RuntimeError("review successful queue proof")
        pool.check_proof(helper, proof.stderr)
        path = research.trial(Path(folder), "parallel", source, [labels[n] for n in LIBRARIES], proof.stderr,
                              tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        pool.check_linked(path.read_bytes(), *(subprocess.check_output(["objdump", flag, path], text=True)
                                               for flag in ["-h", "-t"]))
        for _ in range(2):
            exercise(reference)
            exercise(path)
    if inputs(run) != snapshot:
        raise RuntimeError("changed application or client during comparison")
    print(json.dumps(dict(capture=run.name, capture_status=status, labels=labels,
                          client_sha256=sha256(source).hexdigest(), archive=archive,
                          workers=WORKERS, repetitions=2, expected=EXPECTED.decode().splitlines(),
                          execution="UNPROVED", client_verdict_attempted=False,
                          blocked_by=helper, race_freedom="unestablished")))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
