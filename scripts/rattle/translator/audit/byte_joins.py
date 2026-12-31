"""Check the full release shlex library against Rust, including non-UTF-8 input."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from native_release import compiler
from research import check_dependency_first
from verified import ROOT, WORKSPACE, package, single_release

REQUEST = "shlex@2.0.1"


def inputs(run):
    entry, original, expected, read = single_release(run, REQUEST, "shlex", ("default", "std"))
    change, = entry["transformations"]
    site, = change["sites"]
    if change["rule"] != "byte joins" or not change["fixed_width"] or site["file"] != "bytes.rs":
        raise ValueError("re-review the byte join edit")
    dest = package(entry["label"], "shlex")
    if {p.name for p in original.iterdir()} != {p.name for p in (dest / "src").iterdir()}:
        raise ValueError("different library files")
    for file in original.iterdir():
        data = file.read_bytes()
        if file.name == "bytes.rs":
            call = b"join(&b' ')"
            if data.count(call) != 1 or data.index(call) != site["byte"]:
                raise ValueError("wrong join site")
            data = data.replace(call, b"__jb(&b' ')") + b"\nuse ::rt_join::JoinBytes as _;\n"
        if data != (dest / "src" / file.name).read_bytes():
            raise ValueError(f"unexpected changes to {file.name}")
    helper = read("join-probe.json")
    code = (ROOT / "src/join/library.rs").read_bytes()
    support = dict(library=helper["label"], implementation_sha256=sha256(code).hexdigest())
    if (helper["status"] != {"stage": "passed MIR"} or support != change["support"]
            or support != json.loads((dest / "join.json").read_bytes())
            or (package(helper["label"], "rt_join") / "src/lib.rs").read_bytes() != code):
        raise ValueError("wrong byte join dependency")
    return entry["label"], (ROOT / "fixtures/byte_joins.rs").read_bytes(), expected


def validate(output):
    rows = output.splitlines()
    if len(rows) != 65540 or rows[:2] != [b"0 true []", b"1 true [39, 39]"]:
        raise ValueError("missing cases or incorrect empty input")
    rejected = 0
    for index, row in enumerate(rows):
        number, accepted, data = row.split(b" ", 2)
        pair = index - 4
        nul = index == 3 or (pair >= 0 and (pair < 256 or pair % 256 == 0))
        if int(number) != index or accepted != (b"false" if nul else b"true"):
            raise ValueError(f"wrong NUL handling at row {index}")
        quoted = bytes(json.loads(data))
        if nul != (0 in quoted) or (pair >= 0 and not (
                quoted.startswith(b"first ") and quoted.endswith(b" '' last"))):
            raise ValueError(f"unexpected quoting at row {index}")
        rejected += nul
    return rejected


def run(path):
    label, source, expected = inputs(path)
    with (tempfile.TemporaryDirectory() as directory,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_joins_") as scratch):
        args = compiler([REQUEST], ["shlex"], expected={"shlex": expected})
        rust = Path(directory) / "control"
        subprocess.run([*args, "-", "-o", rust], input=source, check=True)
        translated, proved = check_dependency_first(Path(scratch), label, "quotation", source, [label])
        reference = None
        for program in (rust, translated, translated, rust):
            out = subprocess.run([program], check=True, capture_output=True, timeout=90)
            if out.stderr or (reference is not None and out.stdout != reference):
                raise ValueError((program, "different quote output", out.stderr[:320]))
            reference = out.stdout
        rejected = validate(reference)
    if inputs(path) != (label, source, expected):
        raise ValueError("inputs changed during comparison")
    print("client", sha256(source).hexdigest(), "cases", len(reference.splitlines()),
          "rejected NULs", rejected, "bytes", len(reference), sha256(reference).hexdigest(),
          "matched twice, verdict", proved)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
