"""Exercise disjoint workers, storage, and real consumers in the locked release graph.

The ignored release_worker test runs the two phases against the same
Cargo libraries. Only the private copy receives representation changes.
Pass --consumers for the original optimized downstream clients separately.
"""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

from application import target_units
from measure import digest
from native_release import compiler, exact_reference
from prefetch import instructions
from verified import ROOT, TARGET, tree_hash

DRIVERS = ROOT / "fixtures/reach"


def exercise(binary, controls=True, env=None):
    initial = digest(binary)
    for width in ("1", "2", "4"):
        for _ in range(3):
            result = subprocess.run([binary, width, "valid"], capture_output=True, timeout=90, env=env)
            if result.returncode or result.stderr or result.stdout != f"completed {width} valid\n".encode():
                raise ValueError(result)
        if controls:
            for mode, message in (("duplicate", b"duplicate ordinal"), ("padding", b"ordinal outside range"),
                                  ("overflow", b"uninitialized vector capacity overflow"),
                                  ("length", b"wrong run length")):
                result = subprocess.run([binary, width, mode], capture_output=True, timeout=90, env=env)
                if not result.returncode or message not in result.stderr or result.stdout:
                    raise ValueError(result)
        print(binary.name, width, "workers passed", flush=True)
    if digest(binary) != initial:
        raise ValueError("changed worker program")


# Only compile these. In particular, never probe a missing initialization
# or a data race by executing undefined behavior.
REFUSALS = [
    ("E0505", "let mut x = UninitVec::<u32>::new(2); let a=x.writer();"
               "let _out=unsafe{x.assume_init()}; let _=a.len();"),
    ("E0499", "let mut x = UninitVec::<u32>::new(2); let a=x.writer();"
               "let _other=x.slots_mut(); let _=a.len();"),
    ("E0133", "let mut x=[0u8]; SharedMut::new(&mut x).write(0,1);"),
    ("E0133", "let x = UninitVec::<u32>::new(2); let _out=x.assume_init();"),
    ("E0515", "fn escape<'a>()->&'a mut [u8] {let mut x=[0u8];"
               "unsafe {SharedMut::new(&mut x).range(0..1)}}"),
    ("E0277", "fn send<T:Send>(){} send::<SharedInit<'static,std::rc::Rc<u8>>>();"),
    ("E0277", "fn sync<T:Sync>(){} sync::<SharedMut<'static,std::rc::Rc<u8>>>();"),
    ("E0277", "fn sync<T:Sync>(){} sync::<SeededOnce<&'static std::cell::Cell<u8>,u8>>();"),
]


def refuse_unsafe_clients(args, folder):
    for code, body in REFUSALS:
        source = f"use bald_parallel_write::{{SeededOnce,SharedInit,SharedMut,UninitVec}}; fn main(){{{body}}}"
        command = [*args, "--crate-name", "control", "--emit=metadata", "--error-format=json",
                   "-o", folder / "reject.rmeta", "-"]
        run = subprocess.run(command, input=source, text=True, capture_output=True, timeout=120)
        errors = [item["code"]["code"] for line in run.stderr.splitlines()
                  if (item := json.loads(line))["level"] == "error" and item.get("code")]
        if run.returncode != 1 or errors != [code]:
            raise ValueError((code, body, run.stderr))
    print("rustc rejected", len(REFUSALS), "unsafe clients", flush=True)


def worker(folder, project):
    expected = json.loads((folder / "units.json").read_text())
    args = compiler(["bald-parallel-write"], ["bald_parallel_write", "bald_par", "rayon"], expected=expected)
    driver = DRIVERS / "parallel_write.rs"
    original = folder / "original"
    if not project:
        sysroot = Path(args[0]).parents[1]
        subprocess.run([folder / "observe", *args, "--sysroot", sysroot, "--crate-name", "parallel_write",
                        driver, "-o", original], check=True, env={**os.environ, "REACH_DIR": str(folder)})
        exercise(original)
        refuse_unsafe_clients(args, folder)
        (folder / "original.json").write_text(json.dumps([digest(driver), digest(original), args]))
        return

    info = json.loads((folder / "original.json").read_text())
    if info != [digest(driver), digest(original), args]:
        raise ValueError("release inputs changed")
    ref = next(i for i, arg in enumerate(args) if arg.startswith("bald_parallel_write="))
    if args[ref - 1] != "--extern":
        raise ValueError("ambiguous worker dependency")
    # rustc retains the inherent methods. The isolated method tests also
    # use UFCS to force each extension, whose body runs in Rattle.
    sources = ["rt_vec_parts", "rt_initialized"]
    common = [args[0], "--edition=2024", "--crate-type=rlib", "-O", "-Dwarnings"]
    externs = []
    for name in sources:
        library = folder / f"lib{name}.rlib"
        subprocess.run([*common, folder / (name + ".rs"), "-o", library], check=True)
        externs.extend(["--extern", f"{name}={library}"])
    library = folder / "libbald_parallel_write.rlib"
    flags = args[args.index("-L"):ref - 1] + args[ref + 1:]
    subprocess.run([*common, "--crate-name", "bald_parallel_write", "-Cdebug-assertions=off",
                    *flags, *externs, folder / "client/src/lib.rs", "-o", library], check=True)
    args[ref] = "bald_parallel_write=" + str(library)
    binary = folder / "projected"
    subprocess.run([*args, "-L", f"dependency={folder}", driver, "-o", binary], check=True)
    exercise(binary)
    refuse_unsafe_clients([*args, "-L", f"dependency={folder}"], folder)
    tools = ["miri"] if os.getenv("BALD_WRITE_MIRI") == "1" else []
    tools.extend(filter(None, os.getenv("BALD_WRITE_SANITIZERS", "").split(",")))
    for tool in tools:
        import write_memory
        write_memory.check(folder / "client/src", {n: (folder / (n + ".rs")).read_bytes() for n in sources}, tool)
    if info[:2] != [digest(driver), digest(original)]:
        raise ValueError("worker changed")


CASES = {
    "gdb_order": (b"GDB first names and CU order checked\n",
                  "rayon::iter::plumbing::bridge_producer_consumer::helper::<rayon::iter::enumerate::"
                  "EnumerateProducer<rayon::slice::IterMutProducer<bald_output_gdb_symbols::Grouper>>, "
                  "rayon::iter::for_each::ForEachConsumer<bald_output_gdb_symbols::collect<"
                  "[alloc::vec::Vec<bald_output_gdb_symbols::Pub>]>::{closure#6}>>", 1),
    "veneer_bins": (b"veneer bin ranges checked\n", None, 0),
    "pdb_first": (b"PDB first owners checked\n",
                  "rayon::iter::plumbing::bridge_producer_consumer::helper::<rayon::range::IterProducer<usize>, "
                  "rayon::iter::for_each::ForEachConsumer<bald_pdb_index::index::first_occurrences::{closure#2}>>", 4),
    "reloc_order": (b"stable REL and RELA\n", None, 0),
    "msf_ranges": (b"MSF stream pages checked\n", None, 0),
    "merge_once": (b"lazy fragment maps checked\n", None, 0),
    "hash_slots": (b"owners 1571328\n", "hash_slots::scan", 4),
    "symbol_batches": (b"entries 258 bytes 33411\n", "symbol_batches::main", 2),
    "strtab_chunks": (b"units 16 bytes 4129205\n", "bald_output_strtab::gather", 1),
}


def hash_schedule(symbol, code, hints):
    # Four accesses in three stages. The source order is candidate,
    # slot + incoming bytes, resident bytes. Indices are u32.
    a, b, c, d = hints
    starts = []
    for lead, low, high in [(16, max(a - 12, 0), a), (8, a, b), (4, c, d)]:
        loads = [i for i in range(low, high) if re.fullmatch(
            rf"mov {4 * lead:#x}\(%\w+,%\w+,4\),%\w+", code[i])]
        if len(loads) != 1:
            raise ValueError(f"unexpected index for lead {lead} in {symbol}")
        starts.append(loads[0])
    if c != b + 1 or any(op.startswith("call") for op in code[a:d]):
        raise ValueError("unexpected call between hash prefetches")
    return starts


def check_consumer(name, image):
    expected, symbol, count = CASES[name]
    before = digest(image)
    result = subprocess.run([image], capture_output=True, timeout=120)
    if result.returncode or result.stdout != expected or result.stderr:
        raise ValueError(result)
    if not symbol:
        if digest(image) != before:
            raise ValueError("changed client")
        print(name, expected.decode().strip(), flush=True)
        return
    _, code = instructions(image, symbol)
    hints = [i for i, op in enumerate(code) if op.startswith("prefetcht0 ")]
    if len(hints) != count or any("prefetch" in op and i not in hints for i, op in enumerate(code)):
        raise ValueError(f"missing or out-of-line hints in {symbol}")
    if name in ("hash_slots", "pdb_first"):
        hash_schedule(symbol, code, hints)
    if name == "gdb_order":
        index, = hints
        # GroupedEntry is 32 bytes. Both bounds checks precede the
        # pointer fetch at the name eight entries ahead.
        pattern = [r"lea 0x8\(%\w+\),(%\w+)", r"mov 0x10\(%\w+\),%\w+", r"cmp %\w+,%\w+", r"jae [0-9a-f]+ .*",
                   r"cmp %\w+,%\w+", r"jae [0-9a-f]+ .*", r"mov 0x8\(%\w+\),%\w+", r"shl \$0x5,%\w+",
                   r"mov \(%\w+,%\w+,1\),%\w+", r"prefetcht0 \(%\w+\)"]
        ops = code[index - 9:index + 1]
        if any(not re.fullmatch(pat, op) for pat, op in zip(pattern, ops, strict=True)):
            raise ValueError(f"unexpected GDB name lookahead {ops}")
        at = ops[0].split(",")[-1]
        if (any(not ops[k].endswith("," + at) for k in (2, 4, 7)) or f",{at},1)" not in ops[8]
                or ops[9] != f"prefetcht0 ({ops[8].split(',')[-1]})"):
            raise ValueError("different GDB lookahead register")
    if name == "strtab_chunks":
        asm = subprocess.check_output(["objdump", "-dC", "--no-show-raw-insn", image], text=True)
        funcs = re.findall(r"^[0-9a-f]+ <(.+bald_output_strtab::write.+)>:$", asm, re.M)
        paths = [instructions(image, func) for func in funcs]
        (addresses, ops), = [pair for pair in paths if "sfence" in pair[1]]
        fence, = [i for i, op in enumerate(ops) if op == "sfence"]
        store, = [i for i, op in enumerate(ops) if op.startswith("movntdq ")]
        back = re.match(r"jne ([0-9a-f]+) ", ops[fence - 1])
        if not back or not addresses[store] < addresses[fence] or int(back[1], 16) >= addresses[store]:
            raise ValueError("expected sfence after streaming store loop")
    if digest(image) != before:
        raise ValueError("changed client")
    print(name, expected.decode().strip(), "inline hints", count, flush=True)


PACKAGES = {
    "hash_slots": "bald_hash_slots",
    "symbol_batches": "bald_output_symbols64",
    "strtab_chunks": "bald_output_strtab",
    "merge_once": "bald_layout_merge_types",
    "msf_ranges": "bald_pdb_msf_write",
    "reloc_order": "bald_output_reloc_order",
    "pdb_first": "bald_pdb_index",
}


ADDITIONAL = {
    "gdb_order": "bald_output_gdb_symbols",
    "veneer_bins": "bald_veneer_bins",
}


def selected_units(packages=None):
    # A few registry packages have extra features elsewhere in Bald.
    # Rebuilding only the standalone consumer would miss those features.
    command = ["cargo", "build", "--locked", "-Z", "unstable-options", "--unit-graph",
               "--target", TARGET, "-p", "bald", "--release", "--bin", "bald"]
    cargo = json.loads(subprocess.check_output(command, cwd=ROOT.parents[2],
                       env={**os.environ, "RUSTC_BOOTSTRAP": "1", "CARGO_INCREMENTAL": "0"}))
    units = cargo["units"]
    expected = {}
    for item in units:
        if item["platform"] == TARGET and item["target"]["kind"] != ["custom-build"]:
            target = item["target"]
            expected[target["name"]] = dict(package_id=item["pkg_id"], profile=item["profile"],
                                            source=target["src_path"], kind=target["kind"], features=item["features"])
    verified = target_units(cargo, expected)
    selections = {}
    for name, package in (PACKAGES if packages is None else packages).items():
        pending = [verified[package]]
        selection = {}
        while pending:
            item = pending.pop()
            key = item["target"]["name"]
            if key not in selection:
                record = expected[key]
                selection[key] = dict(record, original_sha256=tree_hash(Path(record["source"]).parent))
                for dep in item["dependencies"]:
                    child = units[dep["index"]]
                    if child["platform"] == TARGET and child["target"]["kind"] == ["lib"]:
                        pending.append(child)
        selections[name] = selection
    return selections


def consumers(root, chosen=None):
    packages = {**PACKAGES, **ADDITIONAL}
    if chosen:
        packages = {k: packages[k] for k in chosen}
    inputs = selected_units(packages)
    for name, expected in inputs.items():
        folder = root / name
        folder.mkdir()
        source = DRIVERS / (name + ".rs")
        before = digest(source)
        binary, _ = exact_reference(folder, name, source.read_bytes(), expected)
        check_consumer(name, binary)
        if digest(source) != before:
            raise ValueError("client source changed")
    if inputs != selected_units(packages):
        raise ValueError("release inputs changed")


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture", type=Path)
    group.add_argument("--project", type=Path)
    group.add_argument("--consumers", action="store_true")
    parser.add_argument("--client", choices=CASES, action="append")
    options = parser.parse_args()
    if options.client and not options.consumers:
        parser.error("--client needs --consumers")
    if options.consumers:
        with tempfile.TemporaryDirectory() as tmp:
            consumers(Path(tmp), options.client)
    else:
        worker(options.project or options.capture, bool(options.project))
