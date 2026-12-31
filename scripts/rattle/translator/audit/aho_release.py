"""Check a generated two-crate search closure against Cargo and a scalar oracle."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import aho_cases
import cpu
import memchr_release
from native_release import compiler
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "aho-corasick@1.1.5"
FEATURES = ["default", "perf-literal", "std"]
TRANSITION = "aho_corasick::nfa::noncontiguous::Transition"
ID = "aho_corasick::util::primitives::"
CASES = {"find": 12672, "iter": 6336, "overlap": 2112, "replace": 6336, "packed": 1056}


def borrowed(entry, counts):
    rule, = (v for v in entry["transformations"] if v.get("rule") == "borrowed byte inputs")
    observed = {k: rule[k] for k in ("parameters", "views", "forwarded", "from")}
    helper = (Path(__file__).parents[1] / "src/borrow_input/views.rs.in").read_bytes()
    if tuple(observed.values()) != counts or sha256(helper).hexdigest() != rule["helper_sha256"]:
        raise ValueError("review borrowed search input conversions")
    return observed


def layout(folder, edit):
    packed = json.loads((folder / "packed.json").read_bytes())
    record = packed[TRANSITION]
    fields = record["fields"]
    if (set(packed) != {TRANSITION} or record["representation"] != {"packed": 1}
            or record["size"] != 9 or record["align"] != 1 or edit["rust_layout"] != [TRANSITION]
            or edit["nominal_types"] != [ID + "SmallIndex", ID + "StateID"]
            or {k: (v["bytes"], v["offset"]) for k, v in fields.items()}
            != {"byte": (1, 0), "next": (4, 1), "link": (4, 5)}):
        raise ValueError("review packed transition layout")
    for name in ("next", "link"):
        if fields[name]["kind"]["nominal"] != {"chain": [ID + "StateID", ID + "SmallIndex"], "integer": "u32"}:
            raise ValueError("unexpected state ID")
    uses = Counter()
    for site in edit["sites"]:
        uses.update(site["operations"])
    if uses != {"id_load": 24, "id_store": 14}:
        raise ValueError("review packed transition uses")
    return uses


def changes(entry, dependency, detector):
    folder = package(entry["label"], "aho_corasick")
    edits = {t["rule"]: t for t in entry["transformations"] if "rule" in t}
    for key, file in [("nominal vector types", "vector-dependency"),
                      ("x86-64 target features", "cpu-dependency"), ("borrowed range selectors", "range_index")]:
        if edits[key] != json.loads((folder / (file + ".json")).read_bytes()):
            raise ValueError("staged translation differs from report")
    vector = edits["nominal vector types"]
    controls = vector["operations"]
    features = edits["x86-64 target features"]
    ids = edits["slice-valued indexing"]
    owners = json.loads((folder / "slice_output.json").read_bytes())
    instructions = {mode: sum(controls[mode].values()) for mode in ("library", "test")}
    sites = Counter(site["kind"] for site in features["sites"])
    if (vector["library"] != dependency["vector"] or features["library"] != detector
            or features["archive"]["sha256"] != dependency["cpu"]["archive"]
            or features["baseline"] != cpu.BASELINE or instructions != {"library": 40, "test": 88}
            or sites != {"attribute": 34, "private macro attribute": 6,
                         "std AVX2 detection": 6, "std SSSE3 detection": 4}
            or ids["element_impls"] != 6 or ids["expanded_element_impls"] != 4 or ids["element_calls"] != [3, 3]
            or owners != ["element:" + ID + name for name in ("PatternID", "SmallIndex", "StateID")]
            or edits["borrowed range selectors"]["brackets"] != {"library": 8, "tests": 8}):
        raise ValueError("review search release transformations")
    return dict(packed=layout(folder, edits["packed integer records"]), vectors=instructions, cpu_sites=sites)


def inputs(path):
    manifest, read = release_probe(path, REQUEST)
    plan = read("plan.json")
    entries = plan["packages"]
    units = read("cargo-units.json")["units"]
    if (manifest["status"] != "succeeded" or plan["roots"] != ["aho_corasick"]
            or set(entries) != {"aho_corasick", "memchr"} or len(units) != 2
            or read("probes.json") != {k: {"stage": "passed MIR"} for k in entries}):
        raise ValueError("expected complete search release probe")
    expected = {}
    for name, unit, request, features in [("aho_corasick", units[0], REQUEST, FEATURES),
                                          ("memchr", units[1], cpu.REQUEST, ["alloc", "default", "std"])]:
        entry = entries[name]
        if (unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or unit["target"]["name"] != name or unit["pkg_id"] != entry["package_id"]
                or not unit["pkg_id"].endswith("#" + request) or unit["features"] != features
                or entry["features"] != features or not entry["eligible"]):
            raise ValueError("unexpected release unit")
        src = Path(unit["target"]["src_path"]).parent
        expected[name] = dict(features=features, package_id=unit["pkg_id"], original_sha256=tree_hash(src))
    edge, = units[0]["dependencies"]
    if (edge["index"] != 1 or edge["extern_crate_name"] != "memchr" or units[1]["dependencies"]
            or entries["aho_corasick"]["dependencies"] != ["memchr"] or entries["memchr"]["dependencies"]):
        raise ValueError("unexpected search dependency graph")
    detector, _, feature = cpu.checked_unit(manifest, read, entries["memchr"], units[1])
    dep = memchr_release.check_edits(entries["memchr"], read, feature)
    main = entries["aho_corasick"]
    views = dict(memchr=borrowed(entries["memchr"], (7, 2, 5, 0)), aho_corasick=borrowed(main, (3, 3, 1, 1)))
    return dict(label=main["label"], memchr=dep, expected=expected, borrowed=views, **changes(main, dep, detector))


def proof(detector):
    return dict(cpu.detector_proof(detector), search_verdict_attempted=False)


def execute(program, lines):
    result = subprocess.run([program], capture_output=True, timeout=90, check=True)
    if result.stderr:
        raise ValueError(f"search application emitted {result.stderr[:200]!r}")
    aho_cases.validate(result.stdout, lines)
    return sha256(result.stdout).hexdigest()


def run(path):
    captured = inputs(path)
    status = proof(captured["memchr"]["cpu"]["label"])
    source = aho_cases.source()
    lines = list(aho_cases.expected())
    if Counter(line.split(b" ", 1)[0].decode() for line in lines) != CASES:
        raise ValueError("changed reference search coverage")
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="aho_") as folder):
        native = Path(tmp) / "native"
        flags = compiler([REQUEST], ["aho_corasick"], expected=captured["expected"])
        subprocess.run([*flags, "-", "-o", native], input=source, check=True)
        out = cpu.translated(Path(folder), captured["label"], source, False)
        stamp = tree_hash(Path(folder))
        hashes = {execute(binary, lines) for _ in range(2) for binary in (native, out / "queries")}
        if len(hashes) != 1 or tree_hash(Path(folder)) != stamp:
            raise ValueError("unstable search run")
    if inputs(path) != captured or aho_cases.source() != source:
        raise ValueError("search inputs changed")
    print(json.dumps(dict(**captured, proof=status, unproved=True, cases=CASES, tested=len(lines),
                          client=sha256(source).hexdigest(), output=hashes.pop(), runtime_build=stamp, repetitions=2)))


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
