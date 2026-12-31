"""Compare the production binary-object file alias with a scoped Rattle build."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import memmap
from alias_trace import exercise
from gnu_boundary import rust_programs, rust_source
from measure import digest
from memmap_abi import CALLS, MUT, check_headers, check_resize
from memmap_trace import PAGE
from native_release import build
from research import bazel, failures, trial
from reservation import check_selection
from slot import disassemble
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

REQUEST = "bald-input-binary-object"
IMAGE = REQUEST.replace("-", "_")
MEM = "bald_memory_advice"
VIEW = "mapped_view"
PROGRAM = "file_alias"
RESIZE = "memmap2"
FIXED = "mremap_rattle_va_1"
CLIENT = Path(__file__).with_suffix(".rs")
WRAPPER = CLIENT.with_name("alias_view.rs")
IMPORTS = dict(CALLS)
IMPORTS.update({"mmap": CALLS["mmap64"], "__errno_location": ("*mut i32", [])})


def stage():
    args = ["cargo", "test", "--locked", "-j1", "bindings::alias::stage_file_alias",
            "--", "--ignored", "--exact", "--show-output"]
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, flush=True)
    result.check_returncode()
    line, = re.findall(r"^alias evidence (.*)$", result.stdout, re.M)
    return json.loads(line)


def original(info, folder):
    args, selected, _ = build([REQUEST, "bald-input-page-discard"], [MEM, "libc", "nix", IMAGE, "memmap2"])
    sources = {}
    for name, data in info.items():
        item = selected[IMAGE if name == VIEW else name]
        src = Path(item["target"]["src_path"]).parent
        if (item["package_id"] != data["package_id"] or sorted(item["features"]) != data["features"]
                or item["target"]["edition"] != data["edition"]):
            raise ValueError("unexpected Cargo package " + name)
        sources[name] = src
    src = folder / "reference"
    src.mkdir()
    shutil.copy(WRAPPER, src / "lib.rs")
    shutil.copy(sources[VIEW] / "mapping.rs", src / "mapping.rs")
    if tree_hash(src) != info[VIEW]["original_sha256"]:
        raise ValueError("Bald's mapping implementation changed")
    # A separate rlib mirrors module privacy and avoids compiling the
    # isolated library and client as a single inline Rust crate.
    lib = src / "libmapped_view.rlib"
    subprocess.run([*args, "-Ctarget-cpu=x86-64-v3", "--crate-name", VIEW, "--crate-type=rlib",
                    src / "lib.rs", "-o", lib], check=True)
    return [*args, "--extern", f"{VIEW}={lib}"], sources


def check_inputs(info):
    dirs = {name: package(u["label"], name) for name, u in info.items()}
    stub = dirs["libc"]
    abi = json.loads((stub / "foreign-bindings.json").read_bytes())
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    rust_source(stub, abi)
    consumers = abi["consumers"]
    if (set(info) != {"libc", MEM, "nix", VIEW, RESIZE}
            or set(consumers) != {MEM.replace("_", "-"), "nix", VIEW, RESIZE}
            or abi["target"] != TARGET or abi["runtime_sha256"] != digest(runtime)
            or abi["proof_sha256"] != digest(stub / "proofs/Lib.antt")
            or not abi["package_id"].endswith("#libc@0.2.189")
            or not info[RESIZE]["package_id"].endswith("#memmap2@0.9.11")
            or not info["nix"]["package_id"].endswith("#nix@0.32.0")
            or any(abi[key] != info["libc"][key] for key in ("package_id", "original_sha256", "features", "edition"))
            or sorted({key for c in consumers.values() for key in c["uses"]}) != sorted(abi["declarations"])):
        raise ValueError("unexpected inputs or ABI")
    for name, entry in consumers.items():
        unit = info[name.replace("-", "_")]
        checks = entry["checks"]
        if (len(checks["mir_sha256"]) != 2 or any(not re.fullmatch("[0-9a-f]{64}", h) for h in checks["mir_sha256"])
                or checks["original_sha256"] != unit["original_sha256"]):
            raise ValueError("missing consumer check for " + name)
    dep = json.loads((dirs[RESIZE] / "errno-dependency.json").read_bytes())
    errno = dep["library"]
    helper = package(errno, "rt_errno")
    memmap.check_compiler(info[RESIZE]["edits"], stub, dirs[RESIZE], runtime, abi, helper, errno)
    return dirs, abi, runtime, helper, errno


def check_edits(info, folder, sources, dirs):
    if info["nix"]["edits"] or tree_hash(dirs["nix"] / "src") != info["nix"]["original_sha256"]:
        raise ValueError("unexpected edit to nix")
    if tree_hash(sources[RESIZE]) != info[RESIZE]["original_sha256"]:
        raise ValueError("resize input changed")
    memmap.check_edits(sources[RESIZE], dirs[RESIZE] / "src")
    change, = info[VIEW]["edits"]
    file = (sources[VIEW] / "mapping.rs").read_bytes()
    name = b"libc::mremap("
    position = file.index(name) + len(b"libc::")
    expected = file.replace(name, f"libc::{FIXED}(".encode())
    view = dirs[VIEW] / "src"
    receipt = json.loads((dirs[VIEW] / "foreign-calls.json").read_bytes())
    if (file.count(name) != 1 or (view / "mapping.rs").read_bytes() != expected
            or (view / "lib.rs").read_bytes() != WRAPPER.read_bytes() or len(list(view.iterdir())) != 2
            or "consumer_label" in receipt or change != dict(receipt, consumer_label=info[VIEW]["label"])
            or change["consumer"] != VIEW or change["package_id"] != f"isolated[{VIEW}]:{info[VIEW]['package_id']}"
            or change["provider_label"] != info["libc"]["label"]
            or change["checked"] != ["library", "test"] or change["provider"] != "libc" or change["removed_imports"]
            or change["rule"] != "variadic C imports" or change["classification"] != "foreign"
            or change["input_sha256"] != info[VIEW]["original_sha256"] or change["output_sha256"] != tree_hash(view)
            or change["sites"] != [{"file": "mapping.rs", "byte": position, "before": "mremap", "after": FIXED,
                                    "import": FIXED, "symbol": "mremap", "promoted": [MUT]}]):
        raise ValueError("unexpected edit to the alias mapping")
    if tree_hash(sources["libc"]) != info["libc"]["original_sha256"]:
        raise ValueError("unexpected C library source")
    mem = sources[MEM]
    root = (mem / "lib.rs").read_bytes()
    parts = [b"pub mod pages;", b"#[cfg(unix)]\npub mod reservation;", b"#[cfg(any(unix, test))]\nconst HUGE: usize = 2 << 20;"]
    src = folder / "selection"
    src.mkdir(exist_ok=True)
    (src / "lib.rs").write_bytes(b"\n".join(parts) + b"\n")
    original = (mem / "reservation.rs").read_bytes()
    (src / "reservation.rs").write_bytes(original)
    pages = (mem / "pages.rs").read_bytes()
    (src / "pages.rs").write_bytes(pages[:pages.index(b"\n/// Page ranges")])
    if any(root.count(x) != 1 for x in parts) or tree_hash(src) != info[MEM]["original_sha256"]:
        raise ValueError("unexpected input for the mapping owner")
    edit, = info[MEM]["edits"]
    check_selection(original, edit, src, dirs[MEM])


def rattle(ws, info, abi, errno, source):
    resize = memmap.proof_diagnostics(info, abi, errno)
    label = info[VIEW]["label"]
    result = bazel(label, check=False)
    if result.returncode == 0:
        raise RuntimeError("review a newly successful theorem")
    actions = failures(result.stderr)
    uses = {"nix": {"sysconf", "__errno_location"}, MEM: {"mmap", "munmap"}, VIEW: {"mmap", "mprotect", FIXED}}
    if set(actions) != {info[k]["label"] + ":" + k for k in uses}:
        raise RuntimeError(result.stderr)
    for name, needed in uses.items():
        target = info[name]["label"] + ":" + name
        diagnostic = result.stderr.split("Checking the theorem of " + target + " failed:", 1)[1].split("found ", 1)[0]
        names = ["::".join(["libc", *abi["declarations"][f]["modules"], f]) for f in needed]
        if (actions[target]["errors"] != len(names)
                or any(diagnostic.count("uses `" + n + "`, which is foreign and unsafe") != 1 for n in names)):
            raise RuntimeError(result.stderr)
    labels = [label, info[RESIZE]["label"]]
    return trial(ws, PROGRAM, source, labels, result.stderr + "\n" + resize, tree_hash(ws), checked=labels, foreign=True)


def linked(programs):
    for name, program in programs.items():
        symbols = subprocess.check_output(["nm", "-D", program], text=True)
        for symbol in ("mmap", "mmap64", "mprotect", "munmap", "mremap", "__errno_location", "sysconf"):
            if not re.search(rf"\bU {symbol}@GLIBC_2\.2\.5$", symbols, re.M):
                raise ValueError(f"expected {symbol} in {name}")
    binary = programs["rattle"]
    # The only resize is inlined into this client. Follow its MAP_FAILED
    # branch all the way to the errno read.
    check_resize(binary, PROGRAM + "::main")
    client = disassemble(binary, PROGRAM + "::main")
    shrink = re.search(r"xor\s+ecx,ecx\s+[0-9a-f]+:\s+call\s+[0-9a-f]+ <libc::unix::linux_like::linux::mremap::adapter>"
                       r"\s+[0-9a-f]+:\s+cmp\s+rax,0xffffffffffffffff\s+[0-9a-f]+:\s+je\s+([0-9a-f]+) ", client)
    if not shrink or not re.search(rf"\s{shrink[1]}:\s+call\s+[0-9a-f]+ <rt_errno::__errno_location::adapter>", client):
        raise ValueError("review inlined shrink and its failure path")
    adapter = f"libc::unix::linux_like::linux::{FIXED}::adapter"
    code = disassemble(binary, "mapped_view::mapping::impl-Mapping::new")
    bridge = disassemble(binary, adapter)
    # The source's byte_add must reach r8. Check this register across the
    # adapter, then verify the actual argument and returned view in strace.
    if (code.count(f"<{adapter}>") != 1
            or not re.search(r"lea\s+r8,\[r9\+rax\*1\].{0,200}mov\s+ecx,0x3\s+[0-9a-f]+:\s+call\s+[0-9a-f]+ <"
                             + re.escape(adapter) + ">", code, re.S)
            or bridge.count("<mremap>") != 1
            or not re.search(r"mov\s+r8,QWORD PTR \[r10-0x40\]\s+[0-9a-f]+:\s+call\s+[0-9a-f]+ <mremap>", bridge)
            or not re.search(r"mov\s+eax,0x8\s+[0-9a-f]+:\s+jmp\s+r11\s*$", disassemble(binary, "mremap"))):
        raise ValueError("review fifth argument, adapter and vector register count")


def audit(info):
    if os.sysconf("SC_PAGE_SIZE") != PAGE or any(os.getenv(k) for k in ["LD_AUDIT", "LD_PRELOAD"]):
        raise ValueError("need 4 KiB pages and a clean loader environment")
    dirs, abi, runtime, helper, errno = check_inputs(info)
    aliases = {k: f"pub use ::core::ffi::{k};" for k in ("c_int", "c_long", "c_void")}
    aliases["MAP_FAILED"] = f"pub const MAP_FAILED: {MUT} = (!0usize) as {MUT};"
    aliases["off64_t"] = "pub type off64_t = i64;"
    aliases["size_t"] = "pub type size_t = usize;"
    aliases[FIXED] = (f'unsafe extern "C" {{ #[link_name = "mremap"] pub fn {FIXED}'
                      f'(v0: {MUT}, v1: usize, v2: usize, v3: i32, v4: {MUT}) -> {MUT}; }}')
    pair = abi["declarations"]
    fixed = pair[FIXED]
    if (any(fixed[k] != pair["mremap"][k] for k in ("symbol", "modules"))
            or fixed["variadic"] != {"fixed": 4, "link_name": "mremap", "promoted": [MUT],
                                     "rust_item": f"pub use self::mremap as {FIXED};"}
            or any((FIXED in c["uses"]) != (k == VIEW) or ("mremap" in c["uses"]) != (k == RESIZE)
                   for k, c in abi["consumers"].items())):
        raise ValueError("review the two mremap signatures")
    check_headers(pair, dirs["libc"], aliases, IMPORTS, 188)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="alias_checks_") as ws):
        folder = Path(tmp).resolve(strict=True)
        source = CLIENT.read_bytes()
        args, sources = original(info, folder)
        inputs = {name: tree_hash(src) for name, src in sources.items()}
        check_edits(info, folder, sources, dirs)
        helpers = [("nix", dirs["nix"]), (MEM, dirs[MEM]), ("rt_errno", helper), (RESIZE, dirs[RESIZE])]
        controls = dict(info, rt_errno={"edition": "2024", "features": []})
        programs = rust_programs(folder, VIEW, PROGRAM, controls, dirs["libc"], dirs[VIEW],
                                 source, args, helpers=helpers)
        programs["rattle"] = rattle(Path(ws), info, abi, errno, source)
        linked(programs)
        exercise(folder, programs, runtime)
        if (check_inputs(info) != (dirs, abi, runtime, helper, errno) or source != CLIENT.read_bytes()
                or WRAPPER.read_bytes() != (dirs[VIEW] / "src/lib.rs").read_bytes()
                or inputs != {name: tree_hash(src) for name, src in sources.items()}):
            raise ValueError("mapping inputs changed")


if __name__ == "__main__":
    audit(stage())
