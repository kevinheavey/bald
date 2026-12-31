"""Execute the original register wrappers and the ones using rt_linux."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import research
from verified import TARGET, WORKSPACE, package, release_probe

REQUEST = "rustix@1.1.5"
BASE = Path("backend/linux_raw")
ARCH = BASE / "arch/x86_64.rs"
REG = BASE / "reg.rs"
OUTPUT = b"raw linux calls matched\n"
FILE = bytes([17]) * 4096 + bytes([35]) * 4096
TRACE = "getpid,close,read,pread64,mmap,munmap,write,exit_group"


def native_inputs(manifest, read, entry, staged):
    edit, = [e for e in entry["transformations"] if e.get("rule") == "Linux register system calls"]
    label = edit["library"]
    if (edit != json.loads((staged / "linux-dependency.json").read_bytes()) or not edit["fixed_width"]
            or edit["classification"] != "foreign"
            or read("linux-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}):
        raise ValueError("unreviewed Linux import")
    record, = edit["files"]
    expected = {"bald_linux_ro0": ("ro", 0), "bald_linux_exit1": ("exit", 1)}
    expected.update({f"bald_linux_{effect}{arity}": (effect, arity)
                     for arity in range(1, 7) for effect in ("ro", "rw")})
    folder = package(label, "rt_linux")
    native = json.loads((folder / "native.json").read_bytes())
    if (record["path"] != str(ARCH) or len(record["calls"]) != 14
            or {c["symbol"]: (c["mode"], c["arguments"]) for c in record["calls"]} != expected
            or native != edit["archive"] or native["target"] != TARGET
            or {k: (v["mode"], v["arguments"]) for k, v in native["symbols"].items()} != expected
            or native["definitions"] != {name: "native.o" for name in expected}
            or not native["requires_review"] or native["undefined"]
            or native["rustc"] != manifest["tools"]["rustc"]
            or native["rustc"] != subprocess.check_output(["rustc", "-Vv"], text=True).strip()):
        raise ValueError("changed Linux helper inputs")
    for name, field in [("host.rs", "host_sha256"), ("native.a", "sha256"), ("src/lib.rs", "bindings_sha256")]:
        if sha256((folder / name).read_bytes()).hexdigest() != native[field]:
            raise ValueError(f"changed {name}")
    return label, native["sha256"], sorted("rt_linux::" + symbol for symbol in expected)


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    entry = read("plan.json")["packages"]["rustix"]
    unit, = [u for u in read("cargo-units.json")["units"]
             if u["target"]["name"] == "rustix" and u["platform"] == TARGET]
    if (not entry["eligible"] or unit["pkg_id"] != entry["package_id"] or not unit["pkg_id"].endswith("#" + REQUEST)
            or unit["features"] != entry["features"] or unit["profile"]["name"] != "release"
            or unit["profile"] != entry["cargo_profile"] or unit["target"]["kind"] != ["lib"]):
        raise ValueError("unexpected Rust library")
    stage = package(entry["label"], "rustix")
    label, archive, symbols = native_inputs(manifest, read, entry, stage)
    source = Path(unit["target"]["src_path"]).parent
    asm = (source / ARCH).read_bytes()
    generated = (stage / "src" / ARCH).read_bytes()
    if (asm.count(b"use core::arch::asm;") != 1
            or asm.replace(b"use core::arch::asm;", b"use ::rt_linux::asm;") != generated):
        raise ValueError("the wrapper bodies changed")
    reg = (source / REG).read_bytes()
    if reg.count(b"struct Opaque(c::c_void);") != 1:
        raise ValueError("review changed register types")
    # Keep the opaque field change separate from the assembly rule. An
    # early run can have the import before the storage rule is applied.
    adjusted = reg.replace(b"struct Opaque(c::c_void);", b"struct Opaque(::core::mem::MaybeUninit<c::c_void>);")
    storage = [e for e in entry["transformations"] if e.get("rule") == "opaque pointer tag storage"]
    if storage:
        edit, = storage
        site, = edit["sites"]
        if site != dict(path=str(REG), byte=reg.index(b"c::c_void", reg.index(b"struct Opaque(")),
                        name="backend::reg::Opaque", field="c::c_void",
                        replacement="::core::mem::MaybeUninit<c::c_void>", pointers=9, size=1, alignment=1):
            raise ValueError("review register type evidence")
    if (stage / "src" / REG).read_bytes() != (adjusted if storage else reg):
        raise ValueError("review changed register conversions")
    template = Path(__file__).with_suffix(".rs.in").read_bytes()
    if any(template.count(key) != 1 for key in (b"// REGISTER TYPES", b"// ASSEMBLY WRAPPERS")):
        raise ValueError("review changed fixture")

    def client(types, calls):
        return template.replace(b"// REGISTER TYPES", b"\n" + types).replace(b"// ASSEMBLY WRAPPERS", b"\n" + calls)

    return (manifest["id"], read("probes.json")["rustix"]["stage"], label, archive, symbols, client(reg, asm),
            client(adjusted, asm), client(adjusted, generated))


def validate(trace):
    # Startup also maps pages and reads files. The final sequence starts
    # with std::process::id() and seven of the dependency's own wrappers.
    calls = [re.sub(" +=", " =", line) for line in trace.splitlines()[-15:]]
    if (len(calls) != 15 or not re.fullmatch(r"getpid\(\) = [1-9][0-9]*", calls[0])
            or calls[:8] != [calls[0]] * 8):
        raise ValueError("unexpected process IDs")
    mapping = re.fullmatch(
        r"mmap\(NULL, 4096, PROT_READ\|PROT_WRITE, MAP_PRIVATE, 0, 0x1000\) = (0x[0-9a-f]+)", calls[11])
    if (not mapping or not int(mapping[1], 16) or int(mapping[1], 16) % 4096
            or calls[8:11] != ["close(-1) = -1 EBADF (Bad file descriptor)",
                              r'read(0, "\21\21\21\21", 4) = 4', r'pread64(0, "\21###", 4, 4095) = 4']
            or calls[12:] != [f"munmap({mapping[1]}, 4096) = 0",
                              r'write(1, "raw linux calls matched\n", 24) = 24', "exit_group(73) = ?"]):
        raise ValueError("unexpected raw calls")


def exercise(folder, binary):
    data = folder / "input.bin"
    trace = folder / "trace"
    for _ in range(2):
        data.write_bytes(FILE)
        with data.open("rb") as source:
            result = subprocess.run(["strace", "-qq", "-e", f"trace={TRACE}", "-o", trace, binary],
                                    stdin=source, capture_output=True, timeout=20)
            if (result.returncode != 73 or result.stdout != OUTPUT or result.stderr
                    or source.tell() != 4 or data.read_bytes() != FILE):
                raise RuntimeError(f"unexpected file, status or output from {binary}: {result!r}")
        validate(trace.read_text())


def compare(run):
    snapshot = inputs(run)
    identifier, stage, label, archive, symbols, original, adjusted, generated = snapshot
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="linux_") as stage_dir:
        path = Path(work)
        for name, source in (("original", original), ("adjusted", adjusted)):
            program = path / name
            subprocess.run(["rustc", "--edition", "2021", "-O", "-Adead_code", "-o", program, "-"],
                           input=source, check=True)
            exercise(path, program)
        program = research.foreign_binary(Path(stage_dir), "raw_calls", generated, [label], symbols)
        exercise(path, program)
    if inputs(run) != snapshot:
        raise RuntimeError("Linux audit inputs changed")
    print(json.dumps(dict(run=identifier, rustix=stage, rt_linux=label, archive=archive, client_verdict=False,
                          wrappers=14, builds=["original", "adjusted", "translated"], repetitions=2,
                          calls_matched=True)))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
