"""Count executed guest instructions in named hash and loop bodies.

This is a code generation witness for supported QEMU 10 x86 logs. It
excludes helpers outside the named bodies. It cannot measure CPU cycles,
cache misses or an instruction's contribution to an elapsed time.
"""
from collections import Counter
import re
import shutil
import subprocess


def selected(name):
    return ("twox_hash" in name or name in ("queries::direct", "queries::streaming")
            or bool(re.search(r"rust_out(?:6direct|9streaming)$", name)))


def instructions(lines):
    blocks = {}
    counts = Counter()
    active = None
    for line in lines:
        if line.startswith("IN: "):
            symbol = line[4:].rstrip()
            active = symbol if selected(symbol) else None
            first = True
        elif active and line.startswith("0x"):
            pc, text = line.split(":", 1)
            # The disassembler may spill the bytes of a long instruction
            # onto a separate line with no mnemonic.
            op = re.sub(r"^(?: +[0-9a-f]{2}(?= |\n))+", "", text).strip()
            if not op:
                continue
            if first:
                # Translation can be retried before executing a block.
                key = active, int(pc, 16)
                blocks[key] = []
                first = False
            blocks[key].append(op)
        elif line.startswith("Trace "):
            _, sep, name = line.rstrip("\n").partition("] ")
            if not sep:
                raise ValueError(f"malformed QEMU trace {line[:50]}")
            if not selected(name):
                continue
            pc = int(line.split("/", 2)[1], 16)
            body = blocks.get((name, pc))
            if not body:
                raise ValueError(f"missing block for {name} at {pc:x}")
            counts[tuple(body)] += 1

    totals = Counter()
    for body, visits in counts.items():
        for op in body:
            mnemonic = op.split()[0]
            totals["instructions"] += visits
            if mnemonic.startswith(("j", "call", "ret")):
                totals["control_transfers"] += visits
            if "pmul" in mnemonic:
                if mnemonic != "vpmuludq" or "%ymm" not in op:
                    raise ValueError(f"unexpected multiply {op}")
                totals["vpmuludq_256"] += visits
            if mnemonic.startswith("vmov") and "(%" in op:
                # AT&T syntax puts the destination last.
                key = "vector_stores" if op.endswith(")") else "vector_loads"
                totals[key] += visits
    if not totals["vpmuludq_256"] or not totals["vector_stores"]:
        raise ValueError("missing vector workload")
    return totals


def increment(records):
    # Subtract the first call, including initialization and feature lookup.
    # Two further calls must add exactly the same number of each operation.
    first, second, third = records
    delta = second.copy()
    delta.subtract(first)
    check = third.copy()
    check.subtract(second)
    if (not delta or any(n < 0 for n in delta.values()) or delta != check
            or delta["vpmuludq_256"] != 2300):
        raise ValueError(f"review per-call counts {delta} {check}")
    return delta


def compare(tmp, programs, checksum):
    qemu = shutil.which("qemu-x86_64")
    if not qemu:
        raise RuntimeError("qemu-x86_64 required for instruction witnesses")
    log = tmp / "blocks.log"
    counts = {}
    for name in ("cargo", "rattle"):
        for mode, operation in enumerate(["direct", "stream"]):
            records = []
            for rounds in (1, 2, 3):
                log.unlink(missing_ok=True)
                result = subprocess.run([qemu, "-cpu", "max", "-d", "in_asm,exec,nochain", "-D", log,
                                         programs[name], str(mode), "65536", str(rounds)],
                                        check=True, capture_output=True, timeout=90)
                expected = f"{(checksum * rounds) % (1 << 128)}\n".encode()
                if result.stdout != expected or result.stderr:
                    raise ValueError("unexpected result during instruction tracing")
                with log.open() as lines:
                    records.append(instructions(lines))
            counts[f"{name}_{operation}"] = increment(records)
    return counts
