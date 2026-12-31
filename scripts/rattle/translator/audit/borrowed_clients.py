"""Check three caller-visible borrows against the release dependency graph."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import aarch64_relax
import application
import automatic_iterators
import debug_strings
import diagnostic_clients
from native_release import private_reference
import research
import system_alloc
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash
import volatile_pool as pool

CREL = "bald-elf-crel"
STRINGS = "bald-macho-strtab"
APPLY = "bald-output-apply-aarch64"
GRAPH = {
    **diagnostic_clients.GRAPHS["bald-error"], **debug_strings.HASH, **aarch64_relax.GRAPH,
    "bald-name-table": ["hashbrown", "rustc_hash"], "rustc_hash": [],
    "bald-aarch64-encoding": [], "bald-binary-read": ["bytemuck"], "bald-elf-amdgpu": [],
    "bald-arithmetic": [],
    "bald-output-apply-util": ["anyhow", "bald-arithmetic", "bald-binary-read", "bald-elf-amdgpu", "bald-elf-types"],
    CREL: ["anyhow", "bald-elf-abi", "bald-error", "bald-reloc-records"],
    STRINGS: ["anyhow", "bald-error", "bald-name-table", "bald-par", "hashbrown", "rayon"],
    APPLY: ["anyhow", "bald-aarch64-encoding", "bald-aarch64-got-relax", "bald-binary-read",
            "bald-elf-types", "bald-error", "bald-output-apply-util"],
}
DIRECT = [CREL, STRINGS, APPLY, "bald-elf-abi", "bald-elf-types", "bald-par", "bald-reloc-records",
          "bytemuck", "anyhow", "rayon"]
CLIENT = ROOT / "fixtures/reach/borrowed_clients.rs"
EXPECTED = (b"crel shared=3 wide=2 empty=1 rejected=8\n"
            b"branch be=false calls=48 errors=16\nbranch be=true calls=48 errors=16\n"
            b"strings workers=1 batches=6 names=1165\nstrings workers=2 batches=6 names=1165\n"
            b"strings workers=4 batches=6 names=1165\n")
IMPORT = b"#[expect(unused_imports)] use ::rt_initialized::InitializedSlice as _; "

# The preceding release capture run-fzshBw generated these three libraries
# before rejecting the unsized calls. Reverse only the new edits and compare
# the entire resulting root with that independent baseline, byte for byte.
BEFORE = {
    CREL: "7bb51cd3b5b6257b9a2ed69bb31dba12f38e415ce045046f9775801d6d9270c8",
    STRINGS: "8a37be0031c44dfbef73180a0f29f796dea2f02468c7660507ddf71d26860d74",
    APPLY: "c9f96de793a6f31843dd052db11b6edef68e8b74f1d8bb99d8c871b399febde3",
}


def initialized(edit, original, generated):
    call = b"out.assume_init_ref()"
    sites = [dict(file="lib.rs", byte=m.start()+4, method="assume_init_ref", import_byte=m.start())
             for m in re.finditer(re.escape(call), original)]
    if (edit["rule"] != "initialized slice methods" or len(sites) != 2 or sites != edit["sites"]
            or generated.count(IMPORT + call) != 2 or generated.count(IMPORT) != 2):
        raise ValueError("changed CREL initialization sites")
    return generated.replace(IMPORT, b"")


def parallel(edit, original, generated):
    application.check_bodies(edit)
    call = b"par.iter_mut(&mut jobs[..count])"
    peer = b"par.into_iter(&mut jobs[..count])"
    item, = edit["edits"]
    route = item["route"].split("/")
    if (edit["rule"] != "forward mutable slice by reference" or item["file"] != "lib.rs"
            or item["argument"] != "keep range borrow" or item["byte"] != original.index(call) + 4
            or (item["from"], item["to"]) != ("iter_mut", "into_iter")
            or len(set(route)) != 4 or len(route) != 4
            or any(not re.fullmatch(r"DefPathHash\(Fingerprint\(\d+, \d+\)\)", s) for s in route)
            or item["terminal"] != "rayon::iter::IntoParallelIterator::into_par_iter"
            or original.count(call) != 1 or generated.count(peer) != 1):
        raise ValueError("changed parallel iterator, range, or target")
    return generated.replace(peer, call)


def callback(edit, original, generated):
    copy, = edit["copies"]
    call = b"short_branch(dst, off, v, rtype == R_AARCH64_CONDBR19, lld, err)?"
    selected = call.replace(b"short_branch", b"__sc0".ljust(len(b"short_branch")))
    if (edit["rule"] != "concrete shared callback calls" or edit["calls"] != 1
            or edit["checked"] != ["library", "test"] or copy["source"] != "short_branch"
            or copy["file"] != "lib.rs" or copy["input"] != 5 or copy["argument"] != "dyn Fn"
            or copy["generated"] != "__sc0" or copy["source_byte"] != original.index(b"short_branch(")
            or original.count(call) != 1 or generated.count(selected) != 1 or generated.count(b"__sc0") != 2):
        raise ValueError("unexpected callback specialization")
    match, = [m for m in re.finditer(rb"\n [^\n]*fn __sc0 [^\n]* ", generated)]
    clone = match.group()
    if sha256(clone).hexdigest() != copy["body_sha256"]:
        raise ValueError("changed private function")
    return generated.replace(clone, b"").replace(selected, call)


def check_root(key, edit, original, generated):
    if edit["classification"] != "experimental":
        raise ValueError("unexpected transformation class")
    control = {STRINGS: parallel, APPLY: callback, CREL: initialized}[key](edit, original, generated)
    if sha256(control).hexdigest() != BEFORE[key]:
        raise ValueError(f"review other changes in {key}")


def inputs(run):
    manifest, read, entries, expected = application.survey(run, GRAPH)
    labels = {k: v["label"] for k, v in entries.items()}
    paths = {k: package(label, k.replace("-", "_")) for k, label in labels.items()}
    automatic_iterators.rules(entries["rayon"], paths["rayon"])
    _, volatile, queue_digest = pool.check_dependencies(read, entries, manifest["tools"]["rustc"])
    system, _, allocator = system_alloc.checked_unit(manifest, read, entries["allocator_api2"])
    command = diagnostic_clients.command(read, entries)

    def helper(kind, name, consumers, file):
        evidence = read(kind + "-probe.json")
        label = evidence["label"]
        package(label, name)
        if evidence["status"] != {"stage": "passed MIR"} or any(
                json.loads((paths[k] / file).read_bytes())["library"] != label for k in consumers):
            raise ValueError(f"missing {name} evidence")
        return label

    pointer = helper("slice-pointer", "rt_slice_ptr", ["allocator_api2"], "slice-pointer.json")
    dispatch = helper("dispatch", "rt_dispatch", ["bald-reloc-records", "either", "foldhash", "hashbrown"],
                      "dispatch-dependency.json")
    vector = helper("vector", "rt_simd", ["bytemuck", "hashbrown"], "vector-dependency.json")
    extension = helper("initialized", "rt_initialized", [CREL], "initialized-methods.json")
    source = (ROOT / "src/initialized/slice.rs").read_bytes()
    digest = sha256(source).hexdigest()
    record = json.loads((paths[CREL] / "initialized-methods.json").read_bytes())
    if (record != dict(library=extension, target=TARGET, source_sha256=digest, rust_facade_sha256=digest)
            or record != entries[CREL]["transformations"][0]["support"]
            or (package(extension, "rt_initialized") / "src/lib.rs").read_bytes() != source):
        raise ValueError("unexpected initialized slice implementation")

    extra = {"allocator_api2": [pointer, system], "hashbrown": [dispatch, vector], "foldhash": [dispatch],
             "bald-reloc-records": [dispatch], "either": [dispatch], "crossbeam_deque": [volatile],
             "bytemuck": [vector], "bald-env": [command], CREL: [extension]}
    for key, deps in GRAPH.items():
        application.check_deps(paths[key], [labels[d] for d in deps] + extra.get(key, []))
    for key in BEFORE:
        path = Path(expected[key.replace("-", "_")]["source"])
        check_root(key, entries[key]["transformations"][0], path.read_bytes(), (paths[key] / "src/lib.rs").read_bytes())
    return (manifest["status"], labels, expected, volatile, system, extension,
            queue_digest, allocator, CLIENT.read_bytes())


def check_proofs(volatile, system, extension):
    system_alloc.system_proof(system)
    proof = research.bazel(extension, check=False)
    wanted = {f"error: `impl-InitializedSlice-T-for-core-mem-MaybeUninit-T-assume_init_{mode}` has goals that proofs/ doesn't answer"
              for mode in ["ref", "mut"]}
    errors = [s for s in proof.stderr.splitlines() if s.startswith("error:")]
    if not proof.returncode or len(errors) != 2 or set(errors) != wanted:
        raise ValueError(f"review initialization proofs\n{proof.stderr[-3000:]}")
    queue = research.bazel(volatile, check=False)
    if not queue.returncode:
        raise ValueError("review successful queue proof")
    pool.check_proof(volatile, queue.stderr)
    return queue.stderr


def exercise(program):
    result = subprocess.run([program], stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
    if result.returncode or result.stderr or result.stdout != EXPECTED:
        raise RuntimeError(f"borrowed clients failed {result!r}")


def compare(run):
    snapshot = inputs(run)
    status, labels, expected, volatile, system, extension, queue_digest, allocator, source = snapshot
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="borrowed_", dir=WORKSPACE) as folder):
        reference = private_reference(Path(tmp), "borrowed_reference", source, expected,
                                      [*DIRECT, "allocator-api2"],
                                      features={"bytemuck": ["avx512_simd", "extern_crate_alloc"]})
        diagnostic = check_proofs(volatile, system, extension)
        image = research.trial(Path(folder), "borrowed", source, [labels[n] for n in DIRECT], diagnostic,
                               tree_hash(package(volatile, "rt_volatile")), checked=volatile, foreign=True)
        pool.check_linked(image.read_bytes(), *(subprocess.check_output(["objdump", flag, image], text=True)
                                               for flag in ["-h", "-t"]))
        for _ in range(2):
            exercise(reference)
            exercise(image)
    if inputs(run) != snapshot:
        raise RuntimeError("application capture or source changed")
    print(json.dumps(dict(capture=run.name, capture_status=status, runtime_matched=True, labels=labels, queue=queue_digest,
                          allocator=allocator, client_sha256=sha256(source).hexdigest(),
                          expected=EXPECTED.decode().splitlines(), repetitions=2,
                          execution="UNPROVED", client_verdict_attempted=False,
                          blocked_by={volatile: 2, system: len(system_alloc.ENTRY), extension: 2})))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
