"""Validate decimal output and the real PE key builder against Rust and Python."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from measure import digest
from native_release import compiler
from research import binary
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

KEYS = ROOT.parents[2] / "crates/bald-pe-incr-model/src/keys.rs"
CLIENT = Path(__file__).with_suffix(".rs")


def inputs(run):
    manifest = json.loads((run / "invocation.json").read_bytes())
    if (manifest["status"] != "succeeded" or manifest["id"] != run.name
            or manifest["args"] != ["probe", "itoa", "--release"]):
        raise ValueError("run a successful release probe for itoa")

    def read(name):
        data = (run / name).read_bytes()
        if sha256(data).hexdigest() != manifest["sha256"][name]:
            raise ValueError(("changed probe input", name))
        return json.loads(data)

    package_info = read("plan.json")["packages"]["itoa"]
    unit, = read("cargo-units.json")["units"]
    label = package_info["label"]
    if (read("probes.json") != {"itoa": {"stage": "passed MIR"}}
            or package_info["package_id"] != unit["pkg_id"] or unit["profile"]["name"] != "release"
            or unit["target"]["name"] != "itoa" or unit["platform"] != TARGET
            or package_info["features"] or unit["features"]):
        raise ValueError("wrong itoa or MIR control")
    edit, = package_info["transformations"]
    item, = edit["sites"]
    if (edit["rule"] != "initialized slice view" or not edit["fixed_width"] or edit["removed_imports"]
            or item["file"] != "lib.rs" or item["element"] != "u8"):
        raise ValueError("re-review the conversion and formatting loop")
    original = Path(unit["target"]["src_path"])
    target = package(label, "itoa") / "src"
    generated = (target / "lib.rs").read_bytes()
    src = original.read_bytes()
    pos, before, after = item["byte"], item["before"].encode(), item["after"].encode()
    files = {p.name for p in original.parent.iterdir()}
    if (files != {"lib.rs", "u128_ext.rs"} or files != {p.name for p in target.iterdir()}
            or digest(original.with_name("u128_ext.rs")) != digest(target / "u128_ext.rs")
            or src[pos:pos+len(before)] != before
            or generated[:len(src)] != src[:pos] + after.ljust(len(before)) + src[pos+len(before):]
            or sha256(generated[len(src):]).hexdigest() != edit["helper_sha256"]):
        raise ValueError("unexpected modifications to the original library")
    function, = re.findall(rb"(?ms)^fn append_number\([^\n]+\n.*?^}\n", KEYS.read_bytes())
    program = CLIENT.read_bytes() + b"\n" + function
    expected = dict(package_id=unit["pkg_id"], features=[], original_sha256=tree_hash(original.parent))
    return label, program, expected


def oracle():
    output = bytearray()
    for n in range(65536):
        output.extend(f"k\0#{n} {n} {n-32768}\n".encode())
    for n in [2**64 - 1, 2**64 - 2, 0, 1, 9, 10, 99, 100, 9999, 10000, 99999999, 100000000]:
        output.extend(f".ref\0ndx={n}\n".encode())
    for n in [-2**127, 2**127 - 1, -1, 0, 1, 2**128 - 1, 10**19 - 1, 10**19]:
        output.extend(f"{n}\n".encode())
    return output


def run(path):
    label, source, expected = inputs(path)
    reference = oracle()
    with (tempfile.TemporaryDirectory() as host,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="decimal_") as scratch):
        args = compiler(["itoa"], ["itoa"], expected={"itoa": expected})
        rust = Path(host) / "control"
        subprocess.run([*args, "-", "-o", rust], input=source, check=True)
        translated, proved = binary(Path(scratch), "decimal", source, [label])
        for program in (rust, translated):
            for _ in range(2):
                out = subprocess.run([program], check=True, capture_output=True, timeout=60)
                if out.stderr or out.stdout != reference:
                    pos = next((i for i, (a, b) in enumerate(zip(out.stdout, reference)) if a != b),
                               min(len(out.stdout), len(reference)))
                    raise ValueError((program, out.stderr[:300], "first different byte", pos))
    if inputs(path) != (label, source, expected):
        raise ValueError("inputs changed")
    print("client", sha256(source).hexdigest(), "rows", reference.count(b"\n"),
          "bytes", len(reference), sha256(reference).hexdigest(), "matched twice, verdict", proved)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
