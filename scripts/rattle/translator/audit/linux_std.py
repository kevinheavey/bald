"""Check libc symbol overlap and compare the Linux and glibc error conventions."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import binding_usage
from verified import TARGET, WORKSPACE, completed, package

HERE = Path(__file__).resolve().parent
LIBRARIES = ("core", "os", "access", "heap", "global", "alloc", "std")


def digest(path):
    from hashlib import file_digest
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def public_functions(source):
    # The generated Linux wrappers are one declaration per line at column zero.
    # The private raw module also contains indented "pub unsafe fn" declarations.
    header, split, _ = source.partition("\nmod raw {")
    hits = re.findall(r"^pub (?:unsafe )?fn (\w+)\(", header, re.M)
    if (not split or not hits or len(set(hits)) != len(hits)
            or len(hits) != len(re.findall(r"^pub .*\bfn\b", header, re.M))):
        raise ValueError("review the generated Linux module format")
    return set(hits)


def imports(declarations):
    result = {}
    for name, entry in declarations.items():
        item = entry["item"]
        if entry["symbol"] is None:
            if item.startswith("unsafe extern"):
                raise ValueError(f"missing C symbol metadata for {name}")
            continue
        head, *checks = item.splitlines()
        if any(row and not re.fullmatch(
                r"const _: \(\) = assert!\(::core::mem::(?:align|size)_of::<[^;]+\);", row) for row in checks):
            raise ValueError(f"unknown declaration suffix for {name}")
        match = re.fullmatch(
            r'unsafe extern "C" \{ (?:#\[link_name = "(\w+)"\] )?pub fn (\w+)\(.*\) -> [^;]+; \}',
            head)
        if not match or match[2] != name:
            raise ValueError(f"review declaration for {name}")
        result[name] = match[1] or name
    return result


def scalar_import(name, declaration):
    """Recognize only simple data, never inline functions or layout-sensitive records."""
    item = declaration["item"]
    if declaration["symbol"] is not None or not re.fullmatch(r"\w+", name, re.ASCII):
        return False
    key = re.escape(name)
    integer = r"[iu](?:8|16|32|64|128|size)"
    return bool(
        re.fullmatch(rf"pub const {key}: {integer} = -?[0-9]+;", item)
        or re.fullmatch(rf"pub type {key} = {integer};", item)
        or (re.fullmatch(r"c_(?:u?(?:char|short|int|long|longlong)|schar|float|double)", name)
            and item == f"pub use ::core::ffi::{name};")
    )


def overlap(surface, packages, probes, public):
    declared = surface["declarations"]
    names = imports(declared)
    symbols = set(names.values())

    def usage(consumers):
        workspace = {}
        scalar = {}
        other = []
        unused = []
        tests = {}
        for name, entry in consumers.items():
            uses = set(entry["uses"])
            inactive, extra = binding_usage.partition(entry, declared)
            if packages[name]["external"] is False:
                if inactive:
                    unused.append(name)
                    continue
                if extra:
                    tests[name] = sorted({names[n] for n in extra if n in names})
                workspace[name] = sorted({names[n] for n in uses if n in names})
                if not workspace[name]:
                    if uses and all(scalar_import(n, declared[n]) for n in uses):
                        scalar[name] = sorted(uses)
                    else:
                        other.append(name)
        used = set().union(*workspace.values())
        return {
            "workspace_consumers": workspace,
            "workspace_inactive_dependencies": sorted(unused),
            "workspace_scalar_libraries_with_test_symbols": tests,
            "workspace_by_symbol": {
                n: sorted(k for k, imports in workspace.items() if n in imports) for n in sorted(used)
            },
            "workspace_scalar_only": scalar,
            "workspace_other_without_symbols": sorted(other),
            "workspace_consumers_passing_mir": sorted(
                name for name in workspace if probes.get(name, {}).get("stage") == "passed MIR"),
            "distinct_symbols": len(used),
            "exact_names": sorted(used & public),
        }

    return {
        "public_linux_functions": len(public),
        "foreign_declarations": len(names),
        "distinct_symbols": len(symbols),
        "exact_names": sorted(public & symbols),
        "direct": usage(surface["consumers"]),
        "forwarded": usage(surface["forwarded_consumers"]),
        "scope": ("Generated declarations, including tests and consumers that can still fail later. "
                  "An edge without a record has unknown demand. Name matches do not establish signature, "
                  "contract, errno or runtime equivalence."),
    }


def direct_edges(packages, direct, units, captured):
    """Count all selected Cargo edges, including consumers with no projected declarations."""
    if len(packages) != len(captured) or {k.replace("-", "_") for k in packages} != captured.keys():
        raise ValueError("inconsistent Cargo targets in the platform inventory")
    workspace = set()
    for name, package_info in packages.items():
        unit = captured[name.replace("-", "_")]
        # An alias can spell the dependency differently. Host builds and
        # build scripts can use a distinct unit of the same Cargo package.
        edges = [edge for edge in unit["dependencies"] if units[edge["index"]] is captured["libc"]]
        if (len(edges) > 1 or package_info["package_id"] != unit["pkg_id"]
                or package_info["dependencies"].count("libc") != len(edges)
                or type(package_info["external"]) is not bool):
            raise ValueError(f"unexpected Cargo dependency on libc in {name}")
        if edges and not package_info["external"]:
            workspace.add(name)
    active = set(direct["workspace_consumers"])
    inactive = set(direct["workspace_inactive_dependencies"])
    if active & inactive or not (active | inactive) <= workspace:
        raise ValueError("unexpected direct workspace binding consumer")
    return {"workspace_dependencies": sorted(workspace),
            "workspace_dependencies_without_record": sorted(workspace - active - inactive)}


def inventory(run, compiler):
    run = run.resolve(strict=True)
    invocation, read = completed(run, ["reach", "bald", "--release"])
    plan = read("plan.json")
    report = read("report.json")
    probes = read("probes.json")
    package_info = plan["packages"]["libc"]
    label = package_info["label"]
    unit = report["expected_units"]["libc"]
    probe = probes["libc"]
    if (plan["target"] != TARGET or report["target"] != TARGET
            or report["validated"] is not True or report["application"] != "bald"
            or plan["action"] != "reach" or plan["scope"]["application"] != "bald"
            or invocation["tools"]["rattle_sha256"] != digest(compiler)
            or not package_info["eligible"] or probe["mir"] is not True
            or package_info["classification"] != probe["stage"]
            or probe["stage"] not in ("native declarations", "partial bindings")
            or label != report["labels"]["libc"] or label != probe["label"]):
        raise ValueError("expected a completed x86-64 release capture with matching libc declarations")
    root = package(label, "libc")
    surface = json.loads((root / "foreign-bindings.json").read_bytes())
    if (surface["crate"] != "libc" or surface["target"] != TARGET
            or [e["bindings"] for e in package_info["transformations"] if "bindings" in e] != [surface]
            or surface["original_sha256"] != unit["original_sha256"]
            or any(surface[k] != package_info[k] or surface[k] != unit[k] for k in ("package_id", "features"))):
        raise ValueError("different libc build")
    source = (WORKSPACE / "library/std/src/os/linux.rt").read_bytes()
    result = overlap(surface, plan["packages"], probes, public_functions(source.decode()))
    cargo = read("cargo-units.json")
    captured = application.target_units(cargo, report["expected_units"])
    result["direct"].update(direct_edges(plan["packages"], result["direct"], cargo["units"], captured))
    result.update(run=run.name, provider=label, linux_source_sha256=sha256(source).hexdigest(),
                  rattle_sha256=invocation["tools"]["rattle_sha256"])
    return result


def trace(text):
    calls = [line for line in text.splitlines() if line.startswith(
        ("fcntl(1,", "fcntl(2147483647,", "read(2147483647,"))]
    expected = [r"fcntl\(1, F_GETFD\)\s+= 0",
                r"fcntl\(2147483647, F_GETFD\)\s+= -1 EBADF \(Bad file descriptor\)",
                r"read\(2147483647, 0x[0-9a-f]+, 1\)\s+= -1 EBADF \(Bad file descriptor\)"]
    if len(calls) != len(expected) or not all(re.fullmatch(rule, line) for rule, line in zip(expected, calls)):
        raise ValueError(f"unexpected descriptor calls {calls}")


def compare(compiler):
    # Both clients inherit an open, non-close-on-exec stdout pipe. No files are
    # opened or closed by the code under test, even on the error path.
    with tempfile.TemporaryDirectory() as work:
        out = Path(work)
        output = {"rust_glibc": "fcntl 0 -1 errno 9 read -1 errno 9",
                  "rattle_linux": "fcntl 0 -9 read -9"}
        subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O",
                        HERE / "linux_std_host.rs", "-o", out / "rust_glibc"], check=True)
        libs = [f"{name}={WORKSPACE}/bazel-bin/library/{name}/{name}.rti" for name in LIBRARIES]
        subprocess.run([compiler, "build", "--unproved", "--crate-name", "calls",
                        "--output", out / "rattle_linux", "--threads", "1",
                        "--library-crates", ",".join(LIBRARIES), "--edition", "calls/2024",
                        "--no-debug-assertions", "calls", *libs,
                        f"calls={HERE}/linux_std_calls.rs,core,std"], check=True)
        for name, expected in output.items():
            log = out / f"{name}.trace"
            proc = subprocess.run(["strace", "-o", log, "-e", "trace=fcntl,read", out / name],
                                  check=True, capture_output=True, env=dict(os.environ, LC_ALL="C"), timeout=30)
            if proc.stdout != (expected + "\n").encode() or proc.stderr:
                raise ValueError(f"unexpected output from {name}: {proc.stdout!r} {proc.stderr!r}")
            trace(log.read_text())
        return dict(output, proved=False)


def main(path):
    compiler = WORKSPACE / "build/rattle"
    result = inventory(Path(path), compiler)
    result["comparison"] = compare(compiler)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
