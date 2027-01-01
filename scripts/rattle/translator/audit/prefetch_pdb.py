"""Keep the complete parallel PDB operation native, including all four hints.

The shared client lends flat buffers for one synchronous call. This tests
a mixed boundary, not an automatic translation or a proof of foreign code.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from measure import digest, measure
import parallel_write as clients
import prefetch
import prefetch_batch
from verified import WORKSPACE

HOST = prefetch.ASSETS / "pdb.rs.in"
REUSE = prefetch.ASSETS / "pdb_reuse.rs.in"
DRIVER = clients.DRIVERS / "pdb_batch.rs"
DIRECT = clients.DRIVERS / "pdb_first.rs"
SYMBOL = clients.CASES["pdb_first"][1]


def operands(addresses, plain, starts, hints):
    # Both rustc builds index 24-byte candidates by three times their
    # ordinal, and shift the home index by five for 32-byte slots.
    a, b, c, d = hints
    candidate = re.fullmatch(r"prefetcht0 (\(%\w+,(%\w+),8\))", plain[a])
    slot = re.fullmatch(r"prefetcht0 (\((%\w+),(%\w+),1\))", plain[b])
    if not candidate or not slot:
        raise ValueError("unexpected candidate or slot address")
    record, offset = candidate.groups()
    home, table, index = slot.groups()

    def exits_stage(op, branch):
        target = re.fullmatch(rf"{branch} ([0-9a-f]+)", op)
        return target and int(target[1], 16) in addresses[d + 2:]

    low = index + "d" if index[2:].isdigit() else "%e" + index[2:]
    triple = [f"lea ({index},{index},2),{offset}"]
    add = [f"lea 0x0(,{index},2),{offset}", f"add {index},{offset}"]
    for start, hint in zip(starts, (a, b, d), strict=True):
        stage = plain[start + 1:hint]
        if (not plain[start].endswith(f"),{low}") or len(stage) < 3
                or not re.fullmatch(rf"cmp {index},%\w+", stage[0]) or stage[0] != plain[starts[0] + 1]
                or not exits_stage(stage[1], "jbe")
                or not (stage[2:3] == triple or stage[2:4] == add)):
            raise ValueError("unexpected candidate stride or bounds check")
        tail = stage[3:] if stage[2:3] == triple else stage[4:]
        if hint == a:
            if tail:
                raise ValueError("unexpected instruction before candidate hint")
            continue
        if (len(tail) != (10 if hint == b else 12) or tail[0] != f"mov {record},{index}"
                or not tail[1].startswith("movabs $0x9e3779b97f4a7c15,")
                or tail[2] != f"imul {tail[1].split(',')[1]},{index}"
                or not re.fullmatch(r"mov %\w+,%ecx", tail[3]) or tail[4] != f"shr %cl,{index}"
                or not re.fullmatch(rf"cmp %\w+,{index}", tail[5]) or not exits_stage(tail[6], "jae")):
            raise ValueError("missing home calculation")
    if plain[b - 7:b - 4] != plain[d - 9:d - 6]:
        raise ValueError("different hash shift or table bound")
    if (plain[b - 3:c + 1] != [f"lea {record},{offset}", f"mov 0x8({offset}),{offset}",
                              f"shl $0x5,{index}", f"prefetcht0 {home}", f"prefetcht0 ({offset})"]
            or plain[d - 5:d - 3] != [f"shl $0x5,{index}", f"cmpl $0xffffffff,0x8{home}"]
            or plain[d - 2:d + 1] != [f"add {table},{index}", f"mov 0x10({index}),{offset}",
                                      f"prefetcht0 ({offset})"]):
        raise ValueError("unexpected incoming or resident byte pointer")


def schedule(addresses, ops):
    hints = [i for i, op in enumerate(ops) if op.startswith("prefetch")]
    if len(hints) != 4 or any(not ops[i].startswith("prefetcht0 (") for i in hints):
        raise ValueError("expected four inline T0 hints")
    a, _, c, d = hints
    starts = clients.hash_schedule(SYMBOL, ops, hints)
    # A short final shard must skip each missing lookahead. Also check
    # the EMPTY test that guards the resident record's byte pointer.
    if len(addresses) != len(ops) or starts[0] < 4 or d + 1 >= len(ops):
        raise ValueError("incomplete shard loop")
    plain = [op.split(" <")[0] for op in ops]
    first = starts[0]
    guard = re.fullmatch(r"lea 0x10\((%\w+)\),(%\w+)", plain[first - 4])
    order = re.fullmatch(r"mov 0x[0-9a-f]+\(%rsp\),(%\w+)", plain[first - 1])
    if not guard or not order or not re.fullmatch(rf"cmp %\w+,{guard[2]}", plain[first - 3]):
        raise ValueError("unexpected order bounds check")
    for lead, start, end in zip((16, 8, 4), starts, (a, c, d), strict=True):
        if (plain[start - 4] != f"lea {lead:#x}({guard[1]}),{guard[2]}"
                or plain[start - 3] != plain[first - 3]
                or plain[start - 1] != plain[first - 1]
                or f"({order[1]},{guard[1]},4)" not in plain[start]
                or plain[start - 2] != f"jae {addresses[end + 1]:x}"):
            raise ValueError(f"missing lookahead guard for {lead}")
    operands(addresses, plain, starts, hints)
    if plain[d - 3] != f"je {addresses[d + 1]:x}":
        raise ValueError("missing EMPTY check")
    if not any(addresses[0] <= int(edge[1], 16) <= addresses[starts[0] - 4] for op in plain[d + 1:]
               if (edge := re.fullmatch(r"j\w+ ([a-f0-9]+)", op))):
        raise ValueError("prefetches outside the shard loop")
    # Compare the actual instructions across final links, keeping all
    # relative branch destinations while allowing the function to move.
    return [re.sub(r"^(j\w+) ([a-f0-9]+)$", lambda m: f"{m[1]} {int(m[2], 16) - addresses[0]}", op)
            for op in plain[starts[0] - 4:d + 1]]


def inspect(binary):
    before = digest(binary)
    prefetch_batch.check_reference(binary, "bald_pdb_first")
    ops = schedule(*prefetch.instructions(binary, SYMBOL))
    for _ in range(2):
        result = subprocess.run([binary], capture_output=True, timeout=120)
        if result.returncode or result.stderr or result.stdout != b"PDB batches checked\n":
            raise ValueError(result)
    if before != digest(binary):
        raise ValueError("changed batch image")
    print("PDB batches passed twice, one call site, four inline hints", before, flush=True)
    return ops


def reuse_control(args, root):
    # Give the native control the same input generator and output oracle.
    # It can retain the prepared views and pool across multiple calls.
    client = DRIVER.read_text()
    common = client[client.index("fn inputs("):client.index("fn check(")]
    control = root / "reuse"
    subprocess.run([*args, "--crate-name=pdb_reuse", "-Cpanic=abort", "-Dwarnings", "-", "-o", control],
                   input=common + REUSE.read_text(), text=True, check=True)
    schedule(*prefetch.instructions(control, SYMBOL))
    return control


def audit(native_only, bench=False):
    def inputs():
        return clients.selected_units({"pdb_first": "bald_pdb_index"})["pdb_first"], [
            digest(path) for path in (HOST, DRIVER, DIRECT, REUSE)
        ]

    selected = inputs()
    # The linker enables an additional bytemuck feature elsewhere.
    # Select its direct consumer and verify the complete feature union.
    args = clients.compiler(["bald-pdb-index", "bald-binary-read"], ["bald_pdb_index", "bald_par", "rayon"],
                            expected=selected[0], features=["bytemuck/avx512_simd"])
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=None if native_only else WORKSPACE, prefix="pdb_batch_") as folder):
        root = Path(folder)
        direct = Path(tmp) / "direct"
        subprocess.run([*args, "--crate-name=pdb_first", DIRECT, "-o", direct], check=True)
        clients.check_consumer("pdb_first", direct)
        schedule(*prefetch.instructions(direct, SYMBOL))
        programs = {"reused": reuse_control(args, Path(tmp))} if bench else {}
        # The Rust caller and archive must not each link a ThinLTO copy
        # of std. Use the same non-LTO native archive in both callers.
        args.remove("-Clto=thin")
        lib = root / "libwalk.a"
        subprocess.run([*args, "--crate-name=pdb_shim", "-Dwarnings", "--crate-type=staticlib",
                        "-Cpanic=abort", HOST, "-o", lib], check=True)
        stamp = digest(lib)
        caller = Path(tmp) / "caller"
        subprocess.run(["rustc", "--edition=2024", "-O", "-Dwarnings", "-Cpanic=abort", "-Ccodegen-units=1",
                        DRIVER, "-o", caller, f"-Lnative={root}", "-lstatic=walk"], check=True)
        native = inspect(caller)
        programs["batch"] = caller
        if not native_only:
            mixed = prefetch_batch.rattle_client(root, DRIVER.read_text())
            if inspect(mixed) != native:
                raise ValueError("different native shard instructions across batch callers")
            programs["mixed"] = mixed
        if bench:
            for workers in (1, 2, 4):
                for rounds in (1, 8):
                    measure(programs, b"PDB timing workload checked\n", args=[str(workers), str(rounds)],
                            workers=workers)
        if stamp != digest(lib) or inputs() != selected:
            raise ValueError("changed PDB batch inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-only", action="store_true")
    parser.add_argument("--bench", action="store_true", help="compare against a reused pool and prepared views")
    options = parser.parse_args()
    audit(options.native_only, options.bench)
