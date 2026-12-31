"""Check a complete generated memory policy against the original Cargo release."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
from measure import digest
import native_release
import policy_trace
import release_client
from verified import ROOT, package, tree_hash

POLICY = "bald-memory-advice"
GRAPH = {
    POLICY: ["bald-par", "libc", "nix"],
    "bald-par": ["rayon"],
    "rayon": ["either", "rayon_core"],
    "rayon_core": ["crossbeam_deque", "crossbeam_utils"],
    "crossbeam_deque": ["crossbeam_epoch", "crossbeam_utils"],
    "crossbeam_epoch": ["crossbeam_utils"],
    "nix": ["bitflags", "cfg_if", "libc"],
    "either": [], "crossbeam_utils": [], "bitflags": [], "cfg_if": [], "libc": [],
}
DRIVER = ROOT / "fixtures/reach/memory_policy.rs"
PROGRAM = "memory_policy"
GET = ("i32", "i32", "i32", "i32")
SET = ("u64", "i32", "i32", "i32")
EXCEPT_ADVISED = ("i32", "u64", "i32", "i32")


def declaration(abi, name, shape):
    """Both production and test calls target the same GNU C symbol."""
    args = ", ".join(f"v{i}: {ty}" for i, ty in enumerate(("i32", *shape)))
    item = f'unsafe extern "C" {{ #[link_name = "prctl"] pub fn {name}({args}) -> i32; }}'
    original = f"pub use self::prctl as {name};"
    row = abi["declarations"][name]
    if (not re.fullmatch("prctl_rattle_va_[1-9][0-9]*", name) or row["item"] != item
            or row["symbol"] != dict(weak=True, ifunc=False, version="GLIBC_2.2.5")
            or row["variadic"] != dict(fixed=1, promoted=list(shape), link_name="prctl", rust_item=original)):
        raise ValueError("wrong prctl argument widths or symbol")
    return item, original


def declarations(folder, abi):
    paths = [folder / "src/lib.rt", folder / "rust/lib.rs", folder / "proofs/Lib.antt"]
    if ([digest(p) for p in paths] != [abi[k] for k in ("source_sha256", "rust_sha256", "proof_sha256")]
            or (folder / "src/lib.rs").exists()):
        raise ValueError("changed C declaration package")
    code, control = [p.read_text() for p in paths[:2]]
    if control.count('unsafe extern "C" { pub fn prctl(v0: i32, ...) -> i32; }') != 1:
        raise ValueError("missing variadic Rust control")
    for command, number in [("PR_SET_THP_DISABLE", 41), ("PR_GET_THP_DISABLE", 42)]:
        text = f"pub const {command}: i32 = {number};"
        if abi["declarations"][command]["item"] != text or code.count(text) != 1 or control.count(text) != 1:
            raise ValueError("wrong Linux THP request")
    names = {}
    for shape in (GET, SET, EXCEPT_ADVISED):
        name, = [n for n, entry in abi["declarations"].items()
                 if n.startswith("prctl_rattle_va_") and entry["variadic"]["promoted"] == list(shape)]
        item, rust = declaration(abi, name, shape)
        if code.count(item) != 1 or control.count(rust) != 1:
            raise ValueError("missing typed prctl")
        names[shape] = name
    for key, required in [(POLICY, (GET, EXCEPT_ADVISED)), ("nix", (SET,))]:
        if not {names[t] for t in required} <= set(abi["consumers"][key]["uses"]):
            raise ValueError("missing prctl approval")
    return names


def checked_calls(path, entries, key):
    calls = json.loads((path / "foreign-calls.json").read_bytes())
    entry = entries[key]
    edits = [edit for edit in entry["transformations"] if edit.get("rule") == "variadic C imports"]
    if (edits != [dict(calls, consumer_label=entry["label"])] or calls["provider"] != "libc"
            or calls["provider_label"] != entries["libc"]["label"] or calls["consumer"] != key
            or calls["package_id"] != entry["package_id"] or calls["checked"] != ["library", "test"]
            or calls["output_sha256"] != tree_hash(path / "src")):
        raise ValueError("changed variadic call evidence")
    return [site for site in calls["sites"] if site["before"] == "prctl"]


def caller(code, original, start, last, request, alias, sites, shape):
    i = original.index(start)
    end = original.index("\n}", original.index(last, i)) + 2
    source = original[i:end]
    staged = source.replace("libc::prctl(", f"libc::{alias}(")
    if (source.count("libc::prctl(") != 1 or request not in source or code.count(staged) != 1
            or not any(s["after"] == s["import"] == alias and s["symbol"] == "prctl"
                       and s["promoted"] == list(shape) for s in sites)):
        raise ValueError("unreviewed THP call or change in policy logic")


def support(read, directory, probe):
    record = json.loads((directory / f"{probe}-dependency.json").read_bytes())
    label = record["library"]
    package(label, f"rt_{probe}")
    if read(f"{probe}-probe.json") != dict(label=label, status={"stage": "passed MIR"}):
        raise ValueError(f"unverified dependency {probe}")
    return label


def byte_steps(original, translated, edit):
    """Check the exercised production suffix as well as the cfg(test) expression."""
    expected = []
    source = original
    for name, argument, in_library in [("self", "offset", True), ("pages", "HUGE", False)]:
        before = f"{name}.address.wrapping_byte_add({argument})"
        after = f"({name}.address as *mut u8).wrapping_add({argument}).cast()"
        if original.count(before.encode()) != 1:
            raise ValueError("changed byte step")
        expected.append(dict(file="huge.rs", byte=original.index(before.encode()), operation="add", qualifier="mut",
                             library=in_library, test=True, before=before, after=after))
        source = source.replace(before.encode(), after.encode())
    if (edit["classification"] != "experimental" or edit["rule"] != "wrapping byte pointer steps"
            or edit["sites"] != expected or translated != source):
        raise ValueError("changed pointer or page advice")
    application.check_bodies(edit)


def checked(run):
    read, entries, selected, abi = application.binding_survey(run, GRAPH, "libc")
    paths = {k: package(unit["label"], k.replace("-", "_")) for k, unit in entries.items()}
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    if abi["runtime_sha256"] != digest(runtime):
        raise ValueError("changed GNU C runtime")
    names = declarations(paths["libc"], abi)
    steps, = (e for e in entries[POLICY]["transformations"] if e.get("rule") == "wrapping byte pointer steps")
    original = Path(selected["bald_memory_advice"]["source"]).parent / "huge.rs"
    byte_steps(original.read_bytes(), (paths[POLICY] / "src/huge.rs").read_bytes(), steps)
    for key, subpath, start, last, request, shape in [
        (POLICY, "lib.rs", "static THP_OFF:", "fn thp_disable_mode()",
         "libc::prctl(libc::PR_GET_THP_DISABLE, 0, 0, 0, 0)", GET),
        ("nix", "sys/prctl.rs", "fn prctl_set_bool(", "fn prctl_set_bool(",
         "libc::prctl(option, status as c_ulong, 0, 0, 0)", SET),
    ]:
        application.checked_reexport(entries, abi, key, "libc")
        original = Path(selected[key.replace("-", "_")]["source"]).parent / subpath
        translated = paths[key] / "src" / subpath
        sites = checked_calls(paths[key], entries, key)
        if key == POLICY and len(sites) != 2:
            raise ValueError("missing library or test THP call")
        caller(translated.read_text(), original.read_text(), start, last, request, names[shape],
               [s for s in sites if s["file"] == subpath], shape)
    labels = {k: unit["label"] for k, unit in entries.items()}
    for key, deps in GRAPH.items():
        helper = {"crossbeam_deque": "volatile", "either": "dispatch"}.get(key)
        extra = [support(read, paths[key], helper)] if helper else []
        application.check_deps(paths[key], [labels[d] for d in deps] + extra)
    return read, selected, labels, abi["runtime_sha256"]


def main(run):
    read, selected, labels, runtime = checked(run)
    source = DRIVER.read_bytes()
    with tempfile.TemporaryDirectory() as name:
        control, artifacts = native_release.exact_reference(Path(name), PROGRAM, source, selected)
        release_client.cargo_configuration(read, selected, control.parent, artifacts)
        rust = policy_trace.check(control)
    rattle = release_client.translated(labels[POLICY], source, PROGRAM, policy_trace.check)
    if rust != rattle or checked(run)[1:] != (selected, labels, runtime) or source != DRIVER.read_bytes():
        raise ValueError("changed policy results or inputs")
    print(json.dumps(dict(proved=False, runtime_sha256=runtime, labels=labels, source=sha256(source).hexdigest(),
                          scenarios=len(rust), operations_per_program=sum(rust.values()), rust=rust, rattle=rattle),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
