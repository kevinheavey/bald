"""Check Bald's prefetch loop, emitted instructions, strict verdict and cost.

This is a measured design experiment. No translator rule depends on this
crate. Both unproved images, including a libc-linked build, are negative controls.
"""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measure import digest, measure
from research import bazel
from verified import ROOT, WORKSPACE, tree_hash

SOURCE = ROOT.parents[2] / "crates/bald-parallel-write/src/lib.rs"
ASSETS = ROOT / "audit/prefetch"


def sources():
    source = SOURCE.read_text()
    start = '#[cfg(target_arch = "x86_64")]\n#[inline(always)]\nfn prefetch_t0('
    if source.count(start) != 1:
        raise ValueError("missing unique prefetch helper")
    first = source.index(start)
    end = source.index("\n}\n", source.index("pub fn prefetch_read_at<", first)) + 3
    reference = source[first:end]
    if sha256(reference.encode()).hexdigest() != "a47c68d940a6b8c69996a472d20113ee08b80b3cee0475c5cb954d7444115c17":
        raise ValueError("review changes to the linker prefetch API")
    # Both Rust builds retain the actual code. In the Rattle build only
    # the intrinsic body changes. Keep the pointer arithmetic in the caller.
    h = reference.index("{")
    dialect = reference[:h + 1] + "\n    prefetch::warm(address.addr());" + reference[reference.index("\n}", h):]
    walk = (ASSETS / "walk.rs.in").read_text()
    return {"inline": reference + walk,
            "call": reference.replace("inline(always)", "inline(never)", 1) + walk,
            "rattle": dialect + walk}


def native(root, name, source):
    file = root / (name + ".rs")
    file.write_text(source)
    path = root / name
    subprocess.run(["rustc", "--edition=2024", "-O", "-Clto=thin", "-Ccodegen-units=1",
                    "--crate-name=hint", file, "-o", path], check=True)
    return path


def build(root, source, mode, *, assembly=ASSETS / "helper"):
    folder = root / mode
    helper = folder / "helper"
    shutil.copytree(assembly, helper)
    if mode == "without":
        # A prefetch has no architecturally observable effect here. Test
        # whether a strict verdict can also be obtained after omitting it.
        spec = helper / "specs/Lib.antt"
        old = spec.read_text()
        site = "prefetcht0 (at rdi 0), "
        if old.count(site) != 1:
            raise RuntimeError("unexpected hint specification")
        spec.write_text(old.replace(site, "").replace("prefetcht0, at, rdi, ret", "ret"))
    if mode not in ("rattle", "without", "unproved", "hosted"):
        raise ValueError(f"unexpected prefetch mode {mode}")
    proved = mode in ("rattle", "without")
    hosted = "cc_deps=[], " if mode == "hosted" else ""
    client = folder / "client"
    (client / "src").mkdir(parents=True)
    (client / "src/main.rs").write_text(source)
    package = f"//{root.name}/{mode}"
    (client / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="hint", crate_edition="2024", const_eval=True, '
        f'debug_assertions=False, o3=True, proved={proved}, fallback=False, '
        f'{hosted}deps=["{package}/helper:prefetch", "//library/std"])\n')
    stamp = tree_hash(folder)
    result = bazel(package + "/client:hint", check=False)
    binary = WORKSPACE / "bazel-bin" / root.name / mode / "client/hint"
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    check = binary.with_suffix(".verdict" if proved else ".unproved")
    other = binary.with_suffix(".unproved" if proved else ".verdict")
    if tree_hash(folder) != stamp or other.exists() or digest(check) != digest(binary):
        raise RuntimeError(f"changed inputs or unexpected proof status for {mode}")
    print(mode, "verdict" if proved else "UNPROVED, inspection only", stamp, digest(binary), flush=True)
    return binary


def instructions(path, symbol):
    asm = subprocess.check_output(["objdump", "-dC", "--no-show-raw-insn", "--disassemble=" + symbol, path],
                                  text=True)
    if asm.count(f"<{symbol}>:") != 1:
        raise ValueError(f"missing unique {symbol} in {path}")
    pairs = re.findall(r"^\s*([a-f0-9]+):[ \t]+(.+)$", asm, re.M)
    return [int(a, 16) for a, _ in pairs], [" ".join(line.split()) for _, line in pairs]


def branches(op, name):
    return re.fullmatch(r"(?:call|jmp) [a-f0-9]+ <" + re.escape(name) + ">", op)


def check(path, mode):
    addresses, code = instructions(path, "hint::walk")
    hot = [op for op in code if "prefetch" in op or "::warm" in op]
    # Check the lookahead, one cache-line load and the stride. The
    # instruction must execute inside the loop, before the byte load.
    mask = [i for i, op in enumerate(code) if op.startswith("lea ") and "0xa700(" in op]
    load = [i for i, op in enumerate(code) if op.startswith("movzbl ")]
    step = [i for i, op in enumerate(code) if op.startswith("add $0x29c0,")]
    if len(mask) != 1 or len(load) != 1 or len(step) != 1 or len(hot) != 1:
        raise ValueError(f"{mode} unexpected walk {code}")
    if not mask[0] < code.index(hot[0]) < load[0] < step[0]:
        raise ValueError(f"{mode} changed order of instructions")
    edges = [int(m[1], 16) for op in code[step[0] + 1:]
             if (m := re.match(r"(?:jb|jne) ([a-f0-9]+) <hint::walk\+", op))]
    if len(edges) != 1 or edges[0] not in addresses[:mask[0] + 1]:
        raise ValueError(f"{mode} missed loop back edge {edges}")
    if mode == "inline":
        if not hot[0].startswith("prefetcht0 ("):
            raise ValueError(hot)
        return
    name = "hint::prefetch_t0" if mode == "call" else "prefetch::warm"
    if not hot[0].startswith("call ") or not branches(hot[0], name):
        raise ValueError(f"{mode} changed hint call {hot}")
    _, body = instructions(path, name)
    if mode == "rattle" or mode == "without":
        if len(body) != 1 or not branches(body[0], name + "::asm-code"):
            raise ValueError(f"{mode} changed hint trampoline {body}")
        _, body = instructions(path, name + "::asm-code")
    if body == ["prefetcht0 (%rdi)", "ret"]:
        return
    if body == ["ret"]:
        raise MissingHint(mode)
    raise ValueError(f"{mode} changed hint body {body}")


class MissingHint(ValueError):
    pass


def audit():
    original = tree_hash(ASSETS)
    inputs = sources()
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="cache_walk_") as shared,
          tempfile.TemporaryDirectory() as tmp):
        programs = {k: native(Path(tmp), k, inputs[k]) for k in ("inline", "call")}
        programs["rattle"] = build(Path(shared), inputs["rattle"], "rattle")
        for name, path in programs.items():
            check(path, name)
        for mode in ("without", "unproved", "hosted"):
            image = build(Path(shared), inputs["rattle"], mode)
            try:
                check(image, mode)
            except MissingHint:
                print(mode, "missing prefetch detected", flush=True)
            else:
                raise ValueError(f"{mode} produced a prefetch, review the control")
        for count, size in ((2**25, 16384), (2**23, 4 * 1024**2)):
            # Each whole cycle visits each 64-byte line once, since
            # the line count is a power of two and the stride is odd.
            if size % (256 * 64) or count % (size // 64) or (size & (size - 1)):
                raise ValueError("invalid cycle")
            measure(programs, f"{count * 255 // 2}\n".encode(), args=[str(count), str(size)], repeats=12)
        if tree_hash(ASSETS) != original or sources() != inputs:
            raise ValueError("changed source inputs")


if __name__ == "__main__":
    audit()
