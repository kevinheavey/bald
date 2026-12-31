"""Compare the unmodified application input-search and argument APIs."""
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

SEARCH = "bald-input-selection"
ARGS = "bald-args-spelling"
GRAPH = {**automatic_iterators.GRAPH, ARGS: ["bald-par"], SEARCH: [ARGS]}
FIXTURES = ROOT / "fixtures/reach"
HELPER = ROOT / "src/bulk/os_collect.rs.in"
EXPECTED = b"input-selection cases=54 visits=162\nwasm operands=14 formats=6 paths=14\n"


def client():
    return (b"mod names {\n" + (FIXTURES / "input_selection.rs").read_bytes()
            + b"\npub fn run() { main(); }\n}\nmod switches {\n"
            + (FIXTURES / "input_switches.rs").read_bytes()
            + b"\n}\nfn main(){ names::run(); switches::run(); }\n")


def check_family(edit, sites):
    if (edit["classification"] != "experimental" or edit["enum"] != "Candidates" or edit["function"] != "find_with"
            or edit["parameter"] != 2 or edit["sites"] != sites
            or [c["mir_opt_level"] for c in edit["comparisons"]] != [0, 3]):
        raise ValueError("unexpected name specialization")
    for comparison in edit["comparisons"]:
        for name in ["original", "specialized"]:
            application.check_bodies(comparison[name])
        impls = comparison["implementations"]
        if len(impls) != 2:
            raise ValueError("missing specialization comparison")
        for evidence in impls:
            shapes = evidence["size_alignment"]
            bodies = evidence["body_fingerprints"]
            if (shapes != {"os": [32, 8], "str": [32, 8]} or set(bodies) != set(shapes)
                    or evidence["removed"] != 6 or evidence["added"] != 12
                    or any(len(group) != 5 or not all(map(application.fingerprint, group.values()))
                           for group in bodies.values())):
                raise ValueError("incomplete name specialization")


def expected_source(before, helper):
    """Reconstruct these particular changes from the original three items."""
    body, = re.findall(rb"^enum Candidates<.*?^}\n\nimpl<.*?^}\n\nfn find_with<.*?^}", before, re.M | re.S)
    sites = {str(before.index(b"find_with(", before.index(b"pub fn " + name + b"<"))): tag
             for name, tag in [(b"find", "str"), (b"find_native", "os")]}
    if before.count(b"find_with(") != len(sites) or len(sites) != 2:
        raise ValueError("review changed input calls")
    root = before.replace(body, b"\n" * body.count(b"\n"))
    for key in [b"str", b"os"]:
        root = root.replace(b"find_with(", b"__bald_borrow_call_" + key + b"(", 1)
    for key, ty in [(b"os", b"::std::ffi::OsStr"), (b"str", b"str")]:
        concrete = (body.replace(b"\n\n", b"\n").replace(b", N: ?Sized", b"")
                    .replace(b"impl<N: ?Sized>", b"impl").replace(b"<'_, N>", b"<'_>")
                    .replace(b"fn find_with<", b"pub(super) fn find_with<"))
        root += (b"\nmod __bald_borrow_" + key + b" {\n" + re.sub(rb"\bN\b", ty, concrete)
                 + b"\n}\nuse crate::__bald_borrow_" + key + b"::find_with as __bald_borrow_call_" + key + b";\n")
    offset = root.index(b"OsString::from_iter(")
    if root.count(b"OsString::from_iter(") != 1:
        raise ValueError("review changed OS construction")
    root = root.replace(b"OsString::from_iter(", b"OsString::__rt_join(")
    root += b"\nuse crate::__rt_os_collect::FromPieces as _;\n\nmod __rt_os_collect {\n" + helper + b"}\n"
    return root, sites, offset


def check_edit(edits, before, after, helper):
    if [e["rule"] for e in edits] != ["specialize private borrowed enum", "collect borrowed OS strings",
                                      "resolved method forwarding"]:
        raise ValueError("review additional input selection changes")
    root, sites, offset = expected_source(before, helper)
    check_family(edits[0], sites)
    join = edits[1]
    application.check_bodies(join)
    site, = join["sites"]
    bodies = join["operation_fingerprints"]
    if (join["classification"] != "experimental" or join["helper_sha256"] != sha256(helper).hexdigest()
            or len(bodies) != 2 or not all(map(application.fingerprint, bodies))
            or site["file"] != "lib.rs" or site["byte"] != offset or site["input"] != "array"
            or not re.fullmatch(r"DefPathHash\(Fingerprint\(\d+, \d+\)\)", site["implementation"])):
        raise ValueError("changed OS string construction")
    exports = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
               rb"(?:pub use ::bald_args_spelling::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")
    if not after.startswith(root) or not re.fullmatch(exports, after[len(root):]):
        raise ValueError("unexpected input selection text")


def inputs(run):
    manifest, read, entries, expected = application.survey(run, GRAPH)
    _, helper, archive = pool.check_dependencies(read, entries, manifest["tools"]["rustc"])
    labels = {n: e["label"] for n, e in entries.items()}
    automatic_iterators.rules(entries["rayon"], package(labels["rayon"], "rayon"))
    for name in [ARGS, SEARCH]:
        ident = name.replace("-", "_")
        path = package(labels[name], ident)
        before = Path(expected[ident]["source"])
        after = path / "src"
        application.check_deps(path, [labels[n] for n in GRAPH[name]])
        if entries[name]["features"] or (before.parent / "wasm.rs").read_bytes() != (after / "wasm.rs").read_bytes():
            raise ValueError(f"changed Wasm switch handling in {name}")
        if name == SEARCH:
            check_edit(entries[name]["transformations"], before.read_bytes(), (after / "lib.rs").read_bytes(),
                       HELPER.read_bytes())
    return manifest["status"], labels, expected, helper, archive, client()


def compare(run):
    snapshot = inputs(run)
    status, labels, expected, helper, archive, source = snapshot
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="input_search_", dir=WORKSPACE) as folder):
        reference = Path(tmp) / "rust"
        args = compiler([SEARCH], ["bald_input_selection"], expected=expected)
        subprocess.run([*args, "-", "-o", reference], input=source, check=True)
        proof = research.bazel(helper, check=False)
        if not proof.returncode:
            raise RuntimeError("review successful queue proof")
        pool.check_proof(helper, proof.stderr)
        target = research.trial(Path(folder), "search", source, [labels[SEARCH]], proof.stderr,
                                tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        pool.check_unused_bindings(target.read_bytes(), *(subprocess.check_output(["objdump", flag, target], text=True)
                                                          for flag in ["-h", "-t"]))
        for _ in range(2):
            for image in [reference, target]:
                result = subprocess.run([image], stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                if result.returncode or result.stderr or result.stdout != EXPECTED:
                    raise RuntimeError(f"input selection failed {result!r}")
    if inputs(run) != snapshot:
        raise RuntimeError("changed inputs during comparison")
    print(json.dumps(dict(capture=run.name, capture_status=status, labels=labels,
                          client_sha256=sha256(source).hexdigest(), archive=archive,
                          repetitions=2, expected=EXPECTED.decode().splitlines(),
                          execution="UNPROVED", client_verdict_attempted=False, queue_exercised=False, blocked_by=helper)))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
