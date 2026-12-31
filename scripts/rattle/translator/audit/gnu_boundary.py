"""Validate, compile and link a single GNU consumer in three configurations."""
import json
from pathlib import Path
import re
import subprocess

from measure import digest
from native_release import compiler
from research import bazel, failures, trial
from verified import ROOT, WORKSPACE, TARGET, package, release_probe, tree_hash


def rust_source(stub, interface):
    """Use a real variadic declaration on the Rust side, even for a single call shape."""
    variadic = [entry for entry in interface["declarations"].values() if "variadic" in entry]
    source = stub / "src/lib.rs"
    if not variadic:
        if "rust_sha256" in interface or digest(source) != interface["source_sha256"]:
            raise ValueError("native declaration source changed")
        return source
    rattle = stub / "src/lib.rt"
    reference = stub / "rust/lib.rs"
    if (source.exists() or digest(rattle) != interface["source_sha256"]
            or digest(reference) != interface["rust_sha256"]):
        raise ValueError("missing or ambiguous variadic declaration sources")
    fixed = rattle.read_text()
    if not fixed.startswith("#![dialect(Rust)]\n") or "..." in fixed:
        raise ValueError("expected Rattle fixed imports")
    for entry in variadic:
        if fixed.count(entry["item"]) != 1:
            raise ValueError("missing fixed import")
        fixed = fixed.replace(entry["item"], entry["variadic"]["rust_item"])
    if fixed.replace("#![dialect(Rust)]", "#![no_std]", 1) != reference.read_text():
        raise ValueError("unexpected divergence between C declarations")
    return reference


def validated(run, request, *, registry=None):
    manifest, read = release_probe(run, request)
    plan = read("plan.json")
    units = plan["packages"]
    platform = units["libc"]
    caller = units[request]
    coverage = read("coverage.json")
    library = request.replace("-", "_")
    supplier_features = ["default", "std"]
    totals = {"external": {"native declarations": 1}, "workspace": {"passed MIR": 1}}
    original_path = ROOT.parents[2] / "crates" / request / "src"
    if registry is not None:
        unit, = [u for u in read("cargo-units.json")["units"] if u["target"]["name"] == library]
        if (unit["pkg_id"] != caller["package_id"] or unit["target"]["kind"] != ["lib"]
                or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or not unit["pkg_id"].endswith(f"#{request}@{registry}")
                or not unit["pkg_id"].startswith("registry+")):
            raise ValueError("unexpected release package")
        original_path = Path(unit["target"]["src_path"]).parent
        supplier_features = ["default", "extra_traits", "std"]
        totals = {"external": {"native declarations": 1, "passed MIR": 1}}
    if (manifest["status"] != "succeeded" or plan["target"] != TARGET or plan["roots"] != [request]
            or set(units) != {request, "libc"} or platform["features"] != supplier_features
            or caller["features"] or caller["target_env"] != "gnu" or not platform["external"]
            or caller["dependencies"] != ["libc"] or caller["external"] != (registry is not None)
            or platform["dependencies"] or coverage["totals"] != totals
            or coverage["native_declarations"] != 1 or plan["native_declarations"] != 1
            or read("probes.json") != {
                request: {"stage": "passed MIR"},
                "libc": {"stage": "native declarations", "mir": True, "label": platform["label"]}}):
        raise ValueError("expected release caller and native declarations")
    stub = package(platform["label"], "libc")
    translated = package(caller["label"], library)
    interface = json.loads((stub / "foreign-bindings.json").read_bytes())
    rust_source(stub, interface)
    entry, = [c for c in platform["transformations"] if "bindings" in c]
    original = tree_hash(original_path)
    libc = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    consumer = interface["consumers"][request]
    checks = consumer["checks"]
    if (entry["bindings"] != interface or not entry["full_library_blocker"] or interface["target"] != TARGET
            or interface["crate"] != "libc" or interface["runtime_sha256"] != digest(libc)
            or any(platform[key] != interface[key] for key in ["edition", "features", "package_id"])
            or set(interface["consumers"]) != {request} or consumer["uses"] != sorted(interface["declarations"])
            or original != checks["original_sha256"] or len(checks["mir_sha256"]) != 2
            or any(not re.fullmatch("[0-9a-f]{64}", h) for h in checks["mir_sha256"])):
        raise ValueError("unexpected GNU/glibc input or consumer checks")
    expected = {"libc": dict(platform, original_sha256=interface["original_sha256"]),
                library: dict(caller, original_sha256=original)}
    return expected, stub, translated, libc, interface


def rust(folder, request, program, expected, stub, translated, source):
    library = request.replace("-", "_")
    args = compiler([request], [library], expected=expected)
    return rust_programs(folder, library, program, expected, stub, translated, source, args)


def rust_programs(folder, library, program, expected, stub, translated, source, args, *, prelude=b"", helpers=()):
    """Compare a locked Cargo artifact with rustc compiling the exact generated packages."""
    rustc = args[0]
    shared = ["--target", TARGET, "-O", "-Ccodegen-units=1", "-Ctarget-cpu=x86-64-v3"]
    # A helper may in turn use the generated declarations. Rustc
    # searches -L dependency for the exact transitive crate hash.
    libraries = ["-L", f"dependency={folder}"]
    for name, root in [("libc", stub), *helpers, (library, translated)]:
        output = folder / f"lib{name}.rlib"
        path = rust_source(stub, json.loads((stub / "foreign-bindings.json").read_bytes())) if name == "libc" else root / "src/lib.rs"
        flags = [arg for f in expected[name]["features"] for arg in ("--cfg", f'feature="{f}"')]
        if name == "libc":
            # The exact supplier spellings include names such as size_t.
            flags.extend(["-A", "non_camel_case_types", "-D", "improper_ctypes"])
        subprocess.run([rustc, *shared, "--edition", expected[name]["edition"], "--crate-type=rlib",
                        "--crate-name", name, *flags, *libraries, path, "-o", output], check=True)
        libraries.extend(["--extern", f"{name}={output}"])
    control = [rustc, *shared, "--edition=2024", "-Clto=thin", "-L", f"dependency={folder}",
               "--extern", f"{library}={folder}/lib{library}.rlib"]
    for name, _ in helpers:
        control.extend(["--extern", f"{name}={folder}/lib{name}.rlib"])
    programs = {}
    for name, command in [("original", [*args, "-Ctarget-cpu=x86-64-v3"]), ("declarations", control)]:
        binary = folder / name
        subprocess.run([*command, "-Cpanic=abort", "--crate-name", program, "-", "-o", binary],
                       input=(prelude if name == "original" else b"") + source, check=True)
        programs[name] = binary
    return programs


def rattle(folder, library, program, expected, source, symbol, *, test_gap=None, same_test=False):
    provider = expected["libc"]["label"]
    caller = expected[library]["label"]
    proof = bazel(provider, check=False)
    products = WORKSPACE / "bazel-bin" / provider[2:]
    if proof.returncode or not all((products / ("libc." + ext)).is_file()
                                   for ext in ("theorem", "typing", "tests.theorem")):
        raise RuntimeError(proof.stderr)
    result = bazel(caller, check=False)
    actions = failures(result.stderr)
    target = caller + ":" + library
    test = target + ".tests"
    wanted = {target, test} if test_gap or same_test else {target}
    symbols = (symbol,) if isinstance(symbol, str) else symbol
    if (not result.returncode or set(actions) != wanted or actions[target]["errors"] != len(symbols)
            or same_test and actions[test]["errors"] != len(symbols)
            or any(result.stderr.count(f"uses `libc::{s}`, which is foreign and unsafe") != 1 + int(same_test)
                   for s in symbols)
            or test_gap and actions[test]["unresolved_names"] != [test_gap]):
        raise RuntimeError("review the proof boundary\n" + result.stderr)
    return trial(folder, program, source, [caller], result.stderr, tree_hash(folder), checked=caller, foreign=True)
