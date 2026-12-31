"""Check byte-key lookup in the complete generated Wasm debug library."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import cpu
import memchr_release
from native_release import private_reference
import research
import system_alloc
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

DEBUG = "bald-wasm-replace-debug"
HASH = {"allocator_api2": [], "equivalent": [], "foldhash": [],
        "hashbrown": ["allocator_api2", "equivalent", "foldhash"]}
GRAPH = {**HASH, "memchr": [], DEBUG: ["hashbrown", "memchr"]}
CLIENT = ROOT / "fixtures/reach/debug_strings.rs"
EXPECTED = b"debug strings unique=8192 lookups=16384 appended=12288\n"


def check_edit(edits, before, after):
    if [e["rule"] for e in edits] != ["borrow concrete lookup key", "resolved method forwarding"]:
        raise ValueError("review additional debug string changes")
    edit = edits[0]
    application.check_bodies(edit)
    site, = edit["sites"]
    call = b"self.known.get(s).copied()"
    if (before.count(call) != 1 or edit["classification"] != "experimental"
            or site["file"] != "strings.rs" or site["byte"] != before.index(call) + len(b"self.known.get(")
            or site["receiver"] != "hashbrown::HashMap<&[u8], u64>" or site["method"] != "get"
            or (site["query"], site["value"]) != ("[u8]", "u64")
            or not all(map(application.fingerprint, [site["before"], site["after"]]))
            or site["before"] == site["after"]
            or before.replace(call, b"self.known.get(&s).copied()") != after):
        raise ValueError("unexpected lookup change")
    control = site["control"]
    size, relocations = control["code_bytes"], control["relocations"]
    if (type(size) is not int or size <= 0 or not re.fullmatch("[0-9a-f]{64}", control["code_sha256"])
            or len(relocations) < 2):
        raise ValueError("missing concrete lookup comparison")
    end = 0
    for offset, kind, symbol, addend in relocations:
        if (any(type(n) is not int for n in (offset, kind, symbol, addend))
                or not end <= offset <= size - 4 or kind not in {2, 4, 9}
                or symbol <= 0 or not -(1 << 63) <= addend < 1 << 63):
            raise ValueError("unexpected lookup relocation")
        end = offset + 4
    return control


def check_source(entry, src):
    path = package(entry["label"], "bald_wasm_replace_debug") / "src"
    root = (path / "lib.rs").read_bytes()
    exports = (b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
               b"pub use ::hashbrown::__bald_dispatch::{ForwardClone};\n"
               b"pub use ::hashbrown::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};\n}\n")
    if (entry["features"] or root != (src / "lib.rs").read_bytes() + exports
            or (src / "filler.rs").read_bytes() != (path / "filler.rs").read_bytes()
            or {f.name for f in path.iterdir()} != {"lib.rs", "filler.rs", "strings.rs"}):
        raise ValueError("review additional debug library changes")
    return check_edit(entry["transformations"], (src / "strings.rs").read_bytes(), (path / "strings.rs").read_bytes())


def dependencies(manifest, read, entries):
    """Check compiler support libraries outside the Cargo dependency graph."""
    labels = {n: e["label"] for n, e in entries.items()}
    paths = {n: package(label, n.replace("-", "_")) for n, label in labels.items()}
    unit, = (u for u in read("cargo-units.json")["units"] if u["platform"] == TARGET and u["target"]["name"] == "memchr")
    detector, _, feature = cpu.checked_unit(manifest, read, entries["memchr"], unit)
    mem = memchr_release.check_edits(entries["memchr"], read, feature)
    system, _, archive = system_alloc.checked_unit(manifest, read, entries["allocator_api2"])
    if not entries["hashbrown"]["package_id"].endswith("#hashbrown@0.15.5"):
        raise ValueError("review different map implementation")
    vector, = (e for e in entries["hashbrown"]["transformations"] if e.get("rule") == "nominal vector types")
    if (vector != json.loads((paths["hashbrown"] / "vector-dependency.json").read_bytes())
            or vector["library"] != mem["vector"]):
        raise ValueError("changed vector dependency")

    def helper(kind, name, consumers, file):
        probe = read(kind + "-probe.json")
        label = probe["label"]
        package(label, name)
        if probe["status"] != {"stage": "passed MIR"} or any(
                json.loads((paths[k] / file).read_bytes())["library"] != label for k in consumers):
            raise ValueError(f"invalid {name} evidence")
        return label

    pointer = helper("slice-pointer", "rt_slice_ptr", ["allocator_api2"], "slice-pointer.json")
    dispatch = helper("dispatch", "rt_dispatch", ["hashbrown", "foldhash"], "dispatch-dependency.json")
    extra = {"allocator_api2": [system, pointer], "memchr": [detector, mem["vector"]],
             "hashbrown": [dispatch, mem["vector"]], "foldhash": [dispatch]}
    for name in paths:
        application.check_deps(paths[name], [labels[d] for d in GRAPH[name]] + extra.get(name, []))
    return labels, detector, system, {"system": archive, "cpu": feature["archive"]}


def inputs(run):
    manifest, read, entries, expected = application.survey(run, GRAPH)
    labels, detector, system, archives = dependencies(manifest, read, entries)
    source = Path(expected["bald_wasm_replace_debug"]["source"]).parent
    control = check_source(entries[DEBUG], source)
    return manifest["status"], labels, expected, detector, system, archives, control, CLIENT.read_bytes()


def reference_client(root, source, expected):
    """Compile the same allocator features selected by the release application."""
    # The isolated library selects only alloc through hashbrown. Other
    # linker roots enable allocator-api2's default features as well.
    return private_reference(root, "debug_strings_reference", source, expected, [DEBUG, "allocator-api2"])


def compare(run):
    snapshot = inputs(run)
    status, labels, expected, detector, system, archives, control, source = snapshot
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="debug_strings_", dir=WORKSPACE) as folder):
        reference = reference_client(Path(tmp), source, expected)
        cpu_check = cpu.detector_proof(detector)
        proof = system_alloc.system_proof(system)
        target = research.trial(Path(folder), "strings", source, [labels[DEBUG]], proof,
                                tree_hash(package(system, "rt_system")), checked=system, foreign=True)
        for _ in range(2):
            for image in [reference, target]:
                result = subprocess.run([image], stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                if result.returncode or result.stderr or result.stdout != EXPECTED:
                    raise RuntimeError(f"debug string pool failed {result!r}")
    if inputs(run) != snapshot:
        raise RuntimeError("changed application or debug client during comparison")
    print(json.dumps(dict(capture=run.name, capture_status=status, labels=labels,
                          client_sha256=sha256(source).hexdigest(), archives=archives, control=control,
                          repetitions=2, expected=EXPECTED.decode().splitlines(), execution="UNPROVED",
                          client_verdict_attempted=False, blocked_by={system: len(system_alloc.ENTRY),
                                                                    detector: cpu_check["foreign"]})))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
