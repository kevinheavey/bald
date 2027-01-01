"""Group four hints at a strict assembly boundary. No package uses this.

This changes *when* three of the hints execute relative to the loads.
Only a walk with independent future addresses can use it. For the original
interleaving at a single foreign boundary see prefetch_batch.py.
"""
import argparse
from pathlib import Path
import re
import shutil
import tempfile

from measure import measure
import prefetch
from verified import WORKSPACE, tree_hash


def sources():
    reference = prefetch.sources()["inline"]
    hot = reference[:reference.index("/// Hint at")]
    driver = "fn main()" + reference.split("fn main()")[1]
    loop = (prefetch.ASSETS / "four.rs.in").read_text()
    signature = "fn warm_four(a:*const u8, b:*const u8, c:*const u8, d:*const u8)"
    host = hot + "#[inline(always)]\n" + signature + """{
        prefetch_t0(a.cast());
        prefetch_t0(b.cast());
        prefetch_t0(c.cast());
        prefetch_t0(d.cast());
    }
    """ + loop + driver
    target = "#[inline(always)]\n" + signature + """{
        prefetch::warm(a.addr(),b.addr(),c.addr(),d.addr());
    }
    """ + loop + driver
    return dict(scalar=reference, grouped=host, call4=host.replace("#[inline(always)]\n" + signature,
                                                                "#[inline(never)]\n" + signature),
                rattle=target)


def change(file, old, new):
    src = file.read_text()
    if src.count(old) != 1:
        raise ValueError(f"changed assembly template {file}")
    file.write_text(src.replace(old, new))


def assembly(root):
    package = root / "four"
    shutil.copytree(prefetch.ASSETS / "helper", package)
    src = package / "src/lib.rt"
    spec = package / "specs/Lib.antt"
    proof = package / "proofs/Lib.antt"
    change(src, "address: usize", "a: usize, b: usize, c: usize, d: usize")
    change(src, "let _ = address;", "let _ = (a,b,c,d);")
    change(spec, "rdi, ret", "rdi, rsi, rdx, rcx, ret")
    change(spec, "prefetcht0 (at rdi 0)", ", ".join(f"prefetcht0 (at {r} 0)" for r in ("rdi", "rsi", "rdx", "rcx")))
    change(proof, "warm-asm-by_hand _ _ _ _ =", "warm-asm-by_hand _ _ _ _ _ _ _ =")
    return package


def inspect(binary, mode):
    if mode == "scalar":
        return prefetch.check(binary, "inline")
    addr, code = prefetch.instructions(binary, "hint::walk")
    hints = [i for i, op in enumerate(code) if op.startswith("prefetch")]
    loads = [i for i, op in enumerate(code) if op.startswith("movzbl ")]
    name = "hint::warm_four" if mode == "call4" else "prefetch::warm"
    calls = [i for i, op in enumerate(code) if prefetch.branches(op, name)]
    if mode == "grouped":
        if calls or len(hints) != 4 or any(not code[i].startswith("prefetcht0 ") for i in hints):
            raise ValueError(code)
    else:
        if hints or len(calls) != 1:
            raise ValueError(code)
        _, helper = prefetch.instructions(binary, name)
        if mode in ("rattle", "unproved"):
            if len(helper) != 1 or not prefetch.branches(helper[0], name + "::asm-code"):
                if mode == "unproved" and helper == ["ret"]:
                    raise prefetch.MissingHint(mode)
                raise ValueError(helper)
            _, helper = prefetch.instructions(binary, name + "::asm-code")
        if helper != [f"prefetcht0 (%{reg})" for reg in ("rdi", "rsi", "rdx", "rcx")] + ["ret"]:
            raise ValueError(helper)
    sites = hints or calls
    if len(loads) != 4 or max(sites) >= min(loads):
        raise ValueError(code)
    # The check is tied to the machine loop. Hints in unrelated helpers
    # and outside the loop never count.
    back = [int(m[1], 16) for op in code[max(loads) + 1:]
            if (m := re.match(r"(?:jb|jne) ([0-9a-f]+) <hint::walk\+", op))]
    if len(back) != 1 or back[0] not in addr[:min(sites) + 1]:
        raise ValueError(code)


def audit(native_only):
    inputs = sources()
    stamp = tree_hash(prefetch.ASSETS)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=None if native_only else WORKSPACE, prefix="four_hints_") as folder):
        root = Path(tmp)
        programs = {k: prefetch.native(root, k, inputs[k]) for k in ("scalar", "grouped", "call4")}
        for name, binary in programs.items():
            inspect(binary, name)
        if not native_only:
            lib = assembly(root)
            programs["rattle"] = prefetch.build(Path(folder), inputs["rattle"], "rattle", assembly=lib)
            inspect(programs["rattle"], "rattle")
            control = prefetch.build(Path(folder), inputs["rattle"], "unproved", assembly=lib)
            try:
                inspect(control, "unproved")
            except prefetch.MissingHint:
                print("detected unproved reference without four hints", flush=True)
            else:
                raise ValueError("unexpected unproved hint support")
        for steps, size in ((2**25, 16384), (2**23, 4 * 1024**2)):
            measure(programs, f"{steps * 255 // 2}\n".encode(), args=[str(steps), str(size)])
        if inputs != sources() or stamp != tree_hash(prefetch.ASSETS):
            raise ValueError("changed grouped walk")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native-only", action="store_true")
    audit(parser.parse_args().native_only)
