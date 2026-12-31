"""Compare the real projected clients, retaining the strict verdict failure."""
import json
from hashlib import sha256
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

import application
from dispatch import instructions
from measure import measure, digest
from native_release import artifacts
from research import trial
from verified import ROOT, WORKSPACE, TARGET, package, report, tree_hash


def packed_client(name, info, original, staged):
    """Check the input *at* the packed pass, including any earlier re-export."""
    before = original
    if name == "aarch64_relax":
        exports = (b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
                   b"pub use ::bald_aarch64_got_relax::__bald_dispatch::{"
                   b"ForwardIterator, ForwardDoubleEndedIterator};\n}\n")
        if (info["dispatch"] != dict(concrete={}, deferred=[], files=[], sha256=sha256(staged).hexdigest())
                or not staged.endswith(exports) or staged.count(exports) != 1):
            raise ValueError("unexpected iterator dispatch in packed client")
        before += exports
    edit, = info["packed"]["sites"]
    if (edit["file"] != "main.rs" or edit["before"] != sha256(before).hexdigest()
            or edit["after"] != sha256(staged).hexdigest() or info["packed"]["sha256"] != edit["after"]
            or edit["before"] == edit["after"] or edit["accesses"] < 1):
        raise ValueError("missing packed client translation")
    if name == "aarch64_relax" and (edit["operations"] != {"init": 24, "read": 1} or edit["accesses"] != 25):
        raise ValueError("changed relocation record operations")
    return edit["accesses"]


def projected(folder, run, diagnostic, reach, name, graph=None, *, source=None):
    if source is None:
        source = ROOT / f"fixtures/reach/{name}.rs"
    manifest = json.loads((run / "invocation.json").read_bytes())
    data = run / "comparison.json"
    if data.name not in manifest["sha256"]:
        raise ValueError(f"comparison did not reach the build in {run}\n{diagnostic[-1600:]}")
    if (manifest["id"] != run.name or manifest["args"][0] != "compare"
            or manifest["sha256"][data.name] != digest(data)):
        raise ValueError("unrecognized comparison")
    info = json.loads(data.read_bytes())
    capture = application.capture(reach, graph)
    if graph is not None:
        selection = info["application_subset"]
        if (selection["application_status"] != "failed" or selection["scope"] != "client only"
                or selection["packages"] != sorted(graph) or selection["driver_sha256"] != digest(source)
                or not selection["roots"] or not set(selection["roots"]) <= graph.keys()):
            raise ValueError("different application selection")
        print("linker survey failed, checked client packages", selection["packages"], flush=True)
    units = {key.replace("-", "_"): label for key, label in capture["labels"].items()}
    if (info["application_capture"] != str(reach) or info["target"] != TARGET
            or info["profile"]["name"] != "release" or info["driver_sha256"] != digest(source)
            or set(info["units"]) != set(units)):
        raise ValueError("stale comparison inputs")
    for dep, label in units.items():
        expected = capture["expected_units"][dep]
        actual = info["units"][dep]
        staged = package(label, dep)
        if (actual["label"] != label or actual["staged_sha256"] != tree_hash(staged / "src")
                or any(actual[k] != expected[k] for k in ["original_sha256", "features", "package_id"])):
            raise ValueError("dependency mismatch")
    label = info["client_label"]
    client = package(label, "driver_compare")
    if info["commands"][-1]["argv"][-1] != label:
        raise ValueError("missing actual client build")
    src = client / "src/main.rs"
    if name == "dispatch":
        edit, = info["storage"]
        if edit["rule"] != "typed static initialization" or len(edit["uses"]) != 3 or len(edit["initializers"]) != 1:
            raise ValueError("missing dispatch translation")
    elif name in {"packed", "aarch64_relax"}:
        count = packed_client(name, info, source.read_bytes(), src.read_bytes())
        print("packed client accesses", count, flush=True)
    elif name == "records":
        original = source.read_bytes()
        edits = info["boolean"]
        family = edits["families"]["bald_binary_read::endian::ByteOrder"]
        if family["owner"] != "bald_binary_read::endian::Order" or len(edits["sites"]) != 2:
            raise ValueError("unexpected byte-order selection")
        calls = []
        for site in sorted(edits["sites"], key=lambda s: s["byte"], reverse=True):
            if site["operation"] != "static call" or site["file"] != "main.rs":
                raise ValueError("unexpected byte-order edit")
            offset = site["byte"]
            name_bytes = original[offset:offset + 5]
            replacement = family["prefix"].encode() + b"_" + name_bytes
            if (sha256(name_bytes).hexdigest() != site["before"]
                    or sha256(replacement).hexdigest() != site["after"]):
                raise ValueError("invalid call evidence")
            original = original[:offset] + replacement + original[offset + 5:]
            calls.append(name_bytes)
        if sorted(calls) != [b"get32", b"put32"] or original != src.read_bytes():
            raise ValueError("unexpected change to byte-order comparison")
    elif digest(src) != digest(source):
        raise ValueError("unexpected change to projected client")
    print("strict comparison", run.name, label, manifest["status"], flush=True)
    if manifest["status"] == "succeeded":
        exe = WORKSPACE / "bazel-bin" / label[2:] / "driver_compare"
        if not info["matched"] or not exe.with_suffix(".verdict").is_file() or digest(exe) != info["executables"]["rattle"]["sha256"]:
            raise ValueError("missing executable or verdict")
        return source, src, exe, True
    if (manifest["status"] != "failed" or "Error: build failed for bazel" not in diagnostic
            or label not in diagnostic or info["matched"]):
        raise ValueError("unexpected comparison failure")
    exe = trial(folder, name, src.read_bytes(), list(capture["labels"].values()), diagnostic, tree_hash(client))
    return source, src, exe, False


def exercise(root, name, clients, capture):
    source, staged, translated, proved = clients
    deps = ["crossbeam_utils", "crossbeam_epoch"]
    rustc, units = artifacts(["bald-par"], deps)
    reach = report(capture, "reach")
    for dep, item in units.items():
        unit = reach["expected_units"][dep]
        if (item["package_id"] != unit["package_id"] or sorted(item["features"]) != sorted(unit["features"])
                or Path(item["target"]["src_path"]) != Path(unit["source"])):
            raise ValueError("different release graph")
    programs = {}
    for key, src in [("original", source), ("generated", staged)]:
        folder = root / key / name
        folder.mkdir(parents=True)
        exe = folder / name
        subprocess.run([*rustc, "--crate-name", name, src, "-o", exe], check=True)
        programs[key] = exe
    programs["rattle" if proved else "rattle_unproved"] = translated
    if name == "dispatch":
        ops = ["read_entry", "write_entry", "swap_entry"]
        code = {k: {op: instructions(exe, op) for op in ops} for k, exe in programs.items()}
        if code["original"] != code["generated"]:
            raise ValueError(code)
        for flavor, instructions_by_op in code.items():
            for op, body in instructions_by_op.items():
                access = [line.split()[0] for line in body if "QWORD PTR [" in line and "rsp" not in line]
                if (access != (["xchg"] if op == "swap_entry" else ["mov"])
                        or any("call" in line or "lock " in line for line in body)):
                    raise ValueError((flavor, op, body))
        print("dispatch instructions", json.dumps(code), flush=True)
        for key, exe in programs.items():
            panic = subprocess.run([exe, "panic"], cwd=root, capture_output=True, timeout=60)
            if b"unwind the owning slot" not in panic.stderr:
                raise RuntimeError(panic)
            if exe == translated:
                if panic.returncode not in (-signal.SIGILL, -signal.SIGABRT) or b"dropped 40003" in panic.stdout:
                    raise RuntimeError(panic)
            elif panic.returncode != 0 or panic.stdout != b"published 42, dropped 40003\n":
                raise RuntimeError(panic)
            print("panic behavior", key, panic.returncode)
        measure(programs, b"published 42, dropped 40001\n", workers=4)
    else:
        measure(programs, b"reclaimed 8193 nodes exactly once\n", workers=2)


def run(folder, name, reach, graph=None, *, source=None):
    path = ROOT / f"fixtures/reach/{name}.rs" if source is None else source
    proc = subprocess.run([ROOT / "run", "compare", reach, path], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, flush=True)
    line, = re.findall(r"^Reports: (.+)$", proc.stdout, re.M)
    return projected(folder, Path(line), proc.stdout, reach, name, graph, source=path)


if __name__ == "__main__":
    reach = Path(sys.argv[1]).resolve(strict=True)
    with (tempfile.TemporaryDirectory(prefix="projection_", dir=WORKSPACE) as scratch,
          tempfile.TemporaryDirectory() as tmp):
        for name in ["dispatch", "reclaim"]:
            exercise(Path(tmp), name, run(Path(scratch), name, reach), reach)
