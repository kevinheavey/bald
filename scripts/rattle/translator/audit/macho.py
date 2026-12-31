"""Check the Mach-O derive order, all disk layouts and signed relocation loads."""
import json
from pathlib import Path
import re
import subprocess
import sys

from dispatch import instructions
from measure import measure
from record_check import compare
from verified import package, report


def inspect(program, language):
    symbols = subprocess.check_output(["nm", "-C", "--defined-only", program], text=True)
    expected = {
        # Rust combines the mask, shifts and sign extension. The Rattle
        # backend emits each source operation. Track both sequences.
        "decode_addend": [{
            "Rust": ["mov eax,DWORD PTR [rdi+0x4]", "shl rax,0x28", "sar rax,0x28", "ret"],
            "Rattle": ["mov eax,DWORD PTR [rdi+0x4]", "and eax,0xffffff", "shl eax,0x8",
                       "sar eax,0x8", "movsxd rax,eax", "ret"],
        }[language]],
        "decode_symbol": [
            ["mov eax,0xffffff", "and eax,DWORD PTR [rdi+0x4]", "ret"],
            ["mov eax,DWORD PTR [rdi+0x4]", "and eax,0xffffff", "ret"],
        ],
    }
    for name, choices in expected.items():
        hits = re.findall(rf"^[\da-f]+ [Tt] ((?:\w+::)?{name})$", symbols, re.M)
        if len(hits) != 1:
            raise ValueError(f"missing relocation read {name}")
        body = [" ".join(op.split()) for op in instructions(program, hits[0])]
        print(language, name, body, flush=True)
        if body not in choices:
            raise ValueError(f"re-review optimized {name}")


def inspect_loops(rust, rattle):
    for language, exe in [("Rust", rust), ("Rattle", rattle)]:
        asm = subprocess.check_output(["objdump", "-C", "-d", "-M", "intel", "--no-show-raw-insn", exe], text=True)
        for name in ("scan_calls", "scan_bulk"):
            body, = re.findall(rf"^[0-9a-f]+ <(?:\w+::)?{name}>:\n(.*?)(?=\n\n)", asm, re.M | re.S)
            calls = re.findall(r"\bcall\s+[^\n]+", body)
            if len(calls) != int(name == "scan_calls") or any("decode_addend" not in c for c in calls):
                raise ValueError(f"unexpected calls in {language} {name}: {calls}")
            branches = re.findall(r"^\s*([a-f0-9]+):\s+j(?!mp)\w+\s+([a-f0-9]+)\s", body, re.M)
            if not any(int(target, 16) < int(pc, 16) for pc, target in branches):
                raise ValueError(f"missing scan loop in {language} {name}")
            vector = bool(re.search(r"\b[xyz]mm[0-9]", body))
            expected = name == "scan_bulk" and language == "Rust"
            if vector != expected:
                raise ValueError(f"re-review vectorization of {language} {name}")
            if expected:
                # A vector register by itself can be a scalar move. Look for
                # the packed extraction and accumulation in the same loop.
                loop = next((body[body.index(target + ":"):body.index(pc + ":")]
                             for pc, target in branches if int(target, 16) < int(pc, 16)), "")
                if any(not re.search(rf"\b{op}\s+xmm", loop) for op in ("pslld", "psrad", "paddq")):
                    raise ValueError("missing packed addend extraction or sum")
            elif name == "scan_bulk":
                if len(re.findall(r"\bmovsxd\s+", body)) != 5 or not re.search(r"\badd\s+rcx,0x4\b", body):
                    raise ValueError("re-review scalar unrolling of the addend scan")
            print(language, name, "calls", calls, "SIMD", vector, flush=True)


def benchmark(rust, rattle):
    inspect_loops(rust, rattle)
    for args in [("calls",), ("inline", "bulk")]:
        measure({"Rust": rust, "Rattle": rattle}, b"33554432 signed reads sum=8774483968\n", args=args, repeats=16)


def main(reach):
    capture = report(reach, "reach")
    names = ["bald_macho_types", "bytemuck"]
    if {name.replace("-", "_") for name in capture["labels"]} != set(names):
        raise ValueError("unexpected Mach-O closure")
    plan = json.loads((reach / "plan.json").read_bytes())
    unit = plan["packages"]["bald-macho-types"]
    if unit["label"] != capture["labels"]["bald-macho-types"]:
        raise ValueError("mismatched Mach-O label")
    package(unit["label"], names[0])
    edits = unit["transformations"]
    orders = [edit for edit in edits if edit["rule"] == "builtin derive order"]
    if ([e["test"] for e in orders] != [False, True] or orders[0]["methods"] != orders[1]["methods"]
            or sum(e["rule"] == "materialized derive" for e in edits) != 36):
        raise ValueError("missing derive comparisons")
    moved = [(m["owner"], m["name"]) for m in orders[0]["methods"]]
    if (len(set(moved)) != 20 or len(moved) != 20 or sum(n == "fmt" for _, n in moved) != 18
            or {k for k in moved if k[1] != "fmt"} != {
                ("RelocationInfo", "eq"), ("RelocationInfo", "assert_fields_are_eq")}):
        raise ValueError("unexpected builtin method movement")
    expected = b"65536 relocations sum=-101091328\n18 records, names, version cutoffs\n"
    proved = compare(reach, capture, "bald-macho-types", names, "macho", expected, inspect, benchmark)
    print("18 Mach-O records and 65536 signed relocations matched twice, verdict", proved)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
