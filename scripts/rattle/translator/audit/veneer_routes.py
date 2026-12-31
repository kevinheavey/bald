"""Compare first-use targets and duplicate sites in the captured parallel veneer code."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import execution_graph as execution
import native_release
import release_client
import research
from verified import ROOT, WORKSPACE, package, tree_hash
import volatile_pool as pool

ROUTES = "bald-veneer-routes"
GRAPH = {
    **execution.GRAPH,
    ROUTES: ["bald-last-level-cache", "bald-par", "bald-pool-topology", "rayon", "rustc_hash"],
    "bald-last-level-cache": ["bald-pool-topology", "nix"],
    "bald-pool-topology": ["bald-cache-domain", "bald-execution", "bald-exiting", "bald-par", "nix"],
    "bald-cache-domain": ["bald-par"],
    "bald-exiting": ["bald-par", "libc", "memmap2", "nix"],
    "memmap2": ["libc"], "rustc_hash": [],
}
FIXTURE = ROOT / "fixtures/reach/veneer_routes.rs"
EXPECTED = "".join(f"workers={n} first-targets=ok last-routes=ok cases=7\n" for n in (1, 2, 4)).encode()


HELPERS = {**execution.HELPERS, "memmap2": ["errno"]}
ORIGINAL = b"par\n        .iter(parts)"
REWRITTEN = b"par\n        .into_iter(&*parts)"
EXPORTS = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
           rb"(?:pub use ::(?:rayon|bald_pool_topology)::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")


def check_edit(edits, before, after):
    """Only the shared iterator call and the generated exports may change."""
    edit, = [v for v in edits if v["rule"] == "forward shared slice by reference"]
    if (sorted(v["rule"] for v in edits) != sorted([edit["rule"], "application binding re-export",
            "resolved method forwarding", "packed integer records"])
            or edit["classification"] != "experimental"):
        raise ValueError("unreviewed changes to the route library")
    site, = edit["edits"]
    if (before.count(ORIGINAL) != 1 or after.count(REWRITTEN) != 1
            or not re.fullmatch(re.escape(before.replace(ORIGINAL, REWRITTEN)) + EXPORTS, after)):
        raise ValueError("unexpected change to the routing algorithm")
    route = site["route"].split("/")
    if (site["file"] != "lib.rs" or site["byte"] != before.index(ORIGINAL) + ORIGINAL.index(b"iter(")
            or site["argument"] != "reborrow shared binding"
            or site["terminal"] != "rayon::iter::IntoParallelIterator::into_par_iter"
            or (site["from"], site["to"]) != ("iter", "into_iter")
            or len(route) != 4 or len(set(route)) != 4
            or any(not re.fullmatch(r"DefPathHash\(Fingerprint\(\d+, \d+\)\)", name) for name in route)):
        raise ValueError("changed shared iterator route")
    application.check_bodies(edit)
    application.check_bodies(edit["unoptimized"])


def checked(run):
    status, read, entries, units, abi, relays, labels, tools, archive = execution.checked(run, GRAPH, HELPERS)
    helper = tools["volatile"]
    if (ROUTES not in relays or abi["consumers"]["nix"]["provider_modules"] != dict(
            application="bald", library=[dict(module="", name="libc")], test=[dict(module="", name="libc")])):
        raise ValueError("changed route re-export")
    before = Path(units["bald_veneer_routes"]["source"]).parent
    after = package(labels[ROUTES], "bald_veneer_routes") / "src"
    files = {p.relative_to(before) for p in before.rglob("*") if p.is_file()}
    if (files != {p.relative_to(after) for p in after.rglob("*") if p.is_file()}
            or any((before / f).read_bytes() != (after / f).read_bytes() for f in files if f != Path("lib.rs"))):
        raise ValueError("changed routing modules")
    check_edit(entries[ROUTES]["transformations"], (before / "lib.rs").read_bytes(), (after / "lib.rs").read_bytes())
    return read, (status, labels, units, relays, helper, archive, FIXTURE.read_bytes())


def exercise(exe):
    proc = subprocess.run([exe], stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    if proc.returncode or proc.stderr or proc.stdout != EXPECTED:
        raise RuntimeError(f"unexpected veneer output {proc!r}")


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, helper, archive, source = inputs
    with (tempfile.TemporaryDirectory() as temp,
          tempfile.TemporaryDirectory(prefix="veneer_", dir=WORKSPACE) as folder):
        rust, artifacts = native_release.exact_reference(Path(temp), "veneer_client", source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        proof = research.bazel(helper, check=False)
        if not proof.returncode:
            raise RuntimeError("review the successful queue proof")
        pool.check_proof(helper, proof.stderr)
        program = research.trial(Path(folder), "veneer_client", source,
                                 [labels[n] for n in (ROUTES, "bald-par", "rayon")], proof.stderr,
                                 tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        pool.check_linked(program.read_bytes(), *(subprocess.check_output(["objdump", flag, program], text=True)
                                                 for flag in ("-h", "-t")))
        for _ in range(2):
            exercise(rust)
            exercise(program)
    if checked(run)[1] != inputs:
        raise ValueError("changed veneer inputs")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[ROUTES],
                          dependencies=len(units) - 1, client_sha256=sha256(source).hexdigest(), archive=archive,
                          checked_replays=relays, repetitions=2, expected=EXPECTED.decode().splitlines(),
                          execution="UNPROVED", blocked_by=helper, client_verdict_attempted=False,
                          race_freedom="unestablished")))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
