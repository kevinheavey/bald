"""Check the native Rattle helpers behind the linker's actual error type.

Use the complete release packages. A strict build happens before any explicitly
unproved executable. Runtime checks do not discharge a missing proof.
"""
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

from dialects import check_mir
from native_release import compiler
from research import binary
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "bald-error-core"
LINK = "bald_error_core"
DEP = "anyhow"
DRIVER = ROOT / "fixtures/error_views.rs"
CASES = (
    "a_boundary_error_wrapped_as_a_cause_keeps_its_category",
    "an_inner_category_takes_precedence",
    "codes_are_stable",
    "peek_reaches_inside_markers",
)
CODES = (
    "invalid-invocation", "invalid-input", "symbol-resolution", "fatal-warnings",
    "unsupported-feature", "environment", "internal-invariant", "cancelled",
)


def verify_helpers(entry, tree, forms):
    def one(op):
        item, = (t for t in entry["transformations"] if t.get("rule", t.get("kind")) == op)
        return item

    callback = one("native callback key")
    table = one("callback tables")
    raw = one("raw pointer views")
    counts = {k: table[k] for k in ("tables", "slots", "promotions", "bindings", "calls")}
    if (counts != dict(tables=1, slots=7, promotions=6, bindings=42, calls=12)
            or raw["view_uses"] != 5 or raw["raw_constructions"] != 1
            or raw["contracts"] != ["ptr-impl-Ref-a-T-deref", "ptr-impl-Mut-a-T-deref_mut"]
            or callback["module"] != "__rattle_callback"):
        raise ValueError("unexpected private dispatch or pointer conversions")
    if (forms["root_counts"] != {"rust_rs": 2} or forms["support"]
            or forms["native_rt"] != {"packages": [DEP], "support": [], "direct_support_users": []}
            or forms["packages"][DEP]["rt_files"] != {
                "__rattle_callback.rt": "native_rt", "__rattle_raw.rt": "native_rt", "ptr.rt": "rust_rt"}):
        raise ValueError("unexpected helper modules or package roots")

    # The two support modules share a specification index. The raw-view
    # pass prepends two lines to the checked callback specification.
    prefix = b"pub mod RawView\npub use Rattle.anyhow.specs.RawView as raw_view\n"
    index = (tree / "specs/Lib.antt").read_bytes()
    if not index.startswith(prefix):
        raise ValueError("missing raw-view specifications")
    for row, module, spec, group in (
        (callback, "__rattle_callback", index[len(prefix):], "Callback"),
        (raw, "__rattle_raw", (tree / "specs/RawView.antt").read_bytes(), "Raw"),
    ):
        source = (tree / "src" / (module + ".rt")).read_bytes()
        if (not source.startswith(b"#![dialect(Rattle)]") or sha256(source).hexdigest() != row["source_sha256"]
                or sha256(spec).hexdigest() != row["specs_sha256"]
                or set(row["proofs"]) != {group + "Laws", group + "Functions"}):
            raise ValueError("helper source or proof inventory changed")
        for name, wanted in row["proofs"].items():
            if sha256((tree / "proofs" / (name + ".antt")).read_bytes()).hexdigest() != wanted:
                raise ValueError("proof source changed for " + name)


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    plan = read("plan.json")
    entries = plan["packages"]
    if (manifest["status"] != "succeeded" or plan["roots"] != [REQUEST] or plan["target"] != TARGET
            or set(entries) != {REQUEST, DEP} or plan["native_declarations"]
            or read("probes.json") != {k: {"stage": "passed MIR"} for k in entries}):
        raise ValueError("expected the complete two-library release probe")
    units = read("cargo-units.json")["units"]
    expected = {}
    labels = {}
    for name, features in ((DEP, ["default", "std"]), (LINK, [])):
        key = name.replace("_", "-")
        entry = entries[key]
        unit, = (u for u in units if u["target"]["name"] == name)
        if (unit["mode"] != "build" or unit["platform"] != TARGET or unit["target"]["kind"] != ["lib"]
                or unit["pkg_id"] != entry["package_id"] or unit["profile"]["name"] != "release"
                or entry["cargo_profile"] != unit["profile"] or unit["features"] != features
                or entry["features"] != features or entry["dependencies"] != ([] if name == DEP else [DEP])):
            raise ValueError("unexpected release library " + key)
        labels[name] = entry["label"]
        staged = package(labels[name], name)
        original = Path(unit["target"]["src_path"]).parent
        expected[name] = dict(package_id=unit["pkg_id"], features=features, original_sha256=tree_hash(original))
        if name == DEP:
            if (not unit["pkg_id"].endswith("#anyhow@1.0.104")
                    or entry["build_script"] != {"cfgs": [], "env_keys": []}):
                raise ValueError("different error dependency or configuration")
            verify_helpers(entry, staged, plan["source_forms"])
        elif (entry["classification"] != "identity" or entry["transformations"]
              or tree_hash(staged / "src") != expected[name]["original_sha256"]):
            raise ValueError("Bald error library or unit tests changed")
    return labels, expected


def dialects(dependency):
    """Isolate implicit Drop bounds with the actual callers and object types."""
    failures = {
        "callback": {
            "doesn't implement `FromSized<Pick<Stamp<": 6,
            "`dyn __RattleErrorVTableMethods + Drop + Send + Sync` doesn't implement `Drop`": 12,
            "a value that can't be dropped is lost here": 2,
            "the field `vtable` of `ErrorImpl` doesn't implement `Drop`": 1,
            "can't move from behind a reference": 1,
        },
        "raw": {
            "doesn't implement `FromSized<Ref<E>>`": 1,
            "has no method `deref` in scope": 1,
            "has no method `deref_mut` in scope": 1,
            "`dyn Display + Debug + Error + Drop + Send + Sync` doesn't implement `Drop`": 1,
        },
    }
    source = package(dependency, DEP) / "src"
    features = ("default", "std")
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)
        standard = shutil.copytree(source, base / "native")
        check_mir(standard / "lib.rs", DEP, 2021, features=features)
        for name, diagnostics in failures.items():
            module = f"__rattle_{name}.rt"
            original = (source / module).read_bytes()
            if original.count(b"#![dialect(Rattle)]") != 1 or original.count(b"T: Drop") != 1:
                raise ValueError("unexpected dialect or generic bounds")
            compat = original.replace(b"#![dialect(Rattle)]", b"#![dialect(Rust)]")
            direct = shutil.copytree(source, base / name)
            (direct / module).write_bytes(compat)
            check_mir(direct / "lib.rs", DEP, 2021, features=features, reject=(
                module, {"in this dialect every type is `Drop`, so an impl can't have this bound": 1}))
            implicit = shutil.copytree(source, base / (name + "_implicit"))
            (implicit / module).write_bytes(compat.replace(b"T: Drop", b"T"))
            check_mir(implicit / "lib.rs", DEP, 2021, features=features, reject=("error.rs", diagnostics))
    print("MIR accepted the original helpers and rejected each Rust-dialect copy "
          "both with and without the explicit Drop bound.", flush=True)


def unit_tests(work, label):
    command = ["cargo", "test", "--release", "--lib", "--locked", "--target", TARGET, "-j1",
               "-p", REQUEST, "--", "--test-threads=1"]
    output = subprocess.check_output(command, cwd=ROOT.parents[2], text=True)
    if (sorted(re.findall(r"^test tests::(\w+) \.\.\. ok$", output, re.M)) != list(CASES)
            or "test result: ok. 4 passed; 0 failed; 0 ignored" not in output):
        raise ValueError(output)
    # Point an isolated test harness directly at the unchanged package.
    (work / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_test")\n'
        f'rattle_test(name="unit", crate="{label}", proved=False, o3=True, fallback=False, debug_assertions=False)\n'
    )
    subprocess.run(["bazel", "test", "--jobs=1", "--nocache_test_results", "--test_output=errors",
                    "//" + work.name + ":unit"], cwd=WORKSPACE, check=True)
    test = (WORKSPACE / "bazel-testlogs" / work.name / "unit/test.log").read_text()
    for name in ("unit_harness", "unit_io_harness"):
        base = WORKSPACE / "bazel-bin" / work.name / name
        if not base.with_suffix(".unproved").is_file() or base.with_suffix(".verdict").exists():
            raise ValueError("missing unproved harness marker")
    if (sorted(re.findall(r"^ok\s+bald_error_core::tests::(\w+)$", test, re.M)) != list(CASES)
            or "4 passed, 0 failed" not in test):
        raise ValueError(test)
    print("Four original Bald tests passed with Cargo and the unproved Rattle harness.", flush=True)


def expected_rows():
    lines = []
    for i, code in enumerate(CODES):
        for j in range(len(CODES)):
            for mode in range(4):
                prefix = "input.o: " if mode else ""
                lines.append(f'{i} {j} {mode} {code} "{prefix}symbols: bad section {8*i+j}"')
    lines.append("384 ownership cases, 256 category chains, 512 shared reads")
    return ("\n".join(lines) + "\n").encode()


def evaluate(binary_path, reference):
    for _ in range(2):
        result = subprocess.run([binary_path], capture_output=True, check=True, timeout=30)
        if result.stdout != reference or result.stderr:
            raise RuntimeError((binary_path, sha256(result.stdout).hexdigest(), result.stderr[:512]))


def main(run):
    os.environ.update(RUST_BACKTRACE="0", RUST_LIB_BACKTRACE="0")
    labels, expected = inputs(run)
    dialects(labels[DEP])
    source = DRIVER.read_bytes()
    reference = expected_rows()
    with tempfile.TemporaryDirectory(prefix="error_views_", dir=WORKSPACE) as tmp:
        work = Path(tmp)
        command = compiler([REQUEST], [LINK, DEP], expected=expected)
        cargo = work / "cargo"
        subprocess.run([*command, DRIVER, "-o", cargo], check=True)
        if source != DRIVER.read_bytes():
            raise ValueError("changed client")
        evaluate(cargo, reference)
        executable, proved = binary(work, "error_views", source, [labels[DEP], labels[LINK]])
        evaluate(executable, reference)
        print("Both optimized clients matched twice.", reference.splitlines()[-1].decode(),
              "SHA-256", sha256(reference).hexdigest(), "client verdict", proved, flush=True)
        unit_tests(work, labels[LINK])
        if inputs(run) != (labels, expected):
            raise RuntimeError("release inputs changed")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
