"""Differential check of the native SIMD library used in a real generation."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from research import bazel, binary
from vector_bits import dependency
from verified import TARGET, WORKSPACE, package, tree_hash


def program():
    template = (Path(__file__).with_suffix(".rs.in").read_text()
                + Path(__file__).with_name("vector_math.rs.in").read_text())
    functions = []
    for bits, prefix in [(128, "_mm"), (256, "_mm256")]:
        cases = [f"{i} => control{bits}::<{i}>(&a, &mut shift, &mut shuffle)," for i in range(256)]
        functions.append(
            template.replace("@bits@", str(bits)).replace("@bytes@", str(bits // 8))
            .replace("@lanes@", str(bits // 64)).replace("@dwords@", str(bits // 32))
            .replace("@prefix@", prefix).replace("@cases@", "\n                ".join(cases)))
    return "\n".join(["""#[repr(align(32))]
struct Block([u8; 96]);

fn next(state: &mut u64) -> u64 {
    *state = (*state).wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state
}
""", *functions, "fn main() { check128(); check256(); math128(); math256(); }\n"])


def arithmetic(name, bits, body):
    if bits not in (128, 256) or name not in ("arithmetic", "accumulate"):
        raise ValueError("unknown kernel")
    reg = "%xmm" if bits == 128 else "%ymm"
    ops = {}
    for line in body:
        op = line.split()[0]
        if op.startswith(("imul", "mul", "vpmull", "vpmuld", "vpmulh", "vpmadd")):
            raise ValueError(f"unexpected multiply in {name}{bits}: {line}")
        if op in ("vpaddq", "vpmuludq", "vpsrlq", "vpshufd", "vpalignr", "vpxor", "vxorps", "vxorpd"):
            registers = re.findall(r"%[xyz]mm\d+", line)
            if len(registers) < 2 or any(not r.startswith(reg) for r in registers):
                raise ValueError(f"split arithmetic in {name}{bits}: {line}")
            if op.startswith(("vpxor", "vxor")) and len(registers) == 3 and registers[0] == registers[1]:
                raise ValueError(f"register clearing is not an input XOR in {name}{bits}: {line}")
            immediate = {"vpsrlq": "$0x20", "vpshufd": "$0x4e", "vpalignr": "$0x8"}.get(op)
            if immediate and name == "accumulate" and line.split()[1].split(",")[0] != immediate:
                raise ValueError(f"changed shift or permutation in {name}{bits}: {line}")
            ops[op] = ops.get(op, 0) + 1
    parts = 512 // bits
    if (ops.get("vpmuludq") != parts
            or ops.get("vpaddq") != (2 if name == "accumulate" else 1) * parts
            or sum(v for k, v in ops.items() if k.startswith(("vpxor", "vxor"))) != parts
            or (name == "accumulate" and
                (ops.get("vpsrlq") != parts or ops.get("vpshufd", 0) + ops.get("vpalignr", 0) != parts))):
        raise ValueError(f"unexpected packed operations in {name}{bits}: {body}")
    return ops


def source_address(exe):
    """Find only the exact length-prefixed file name in the Rattle image."""
    tag = (Path(*exe.parts[-3:-1]) / "src/main.rs").as_posix().encode()
    if len(tag) >= 128:
        raise ValueError("source name no longer fits a single length byte")
    headers = subprocess.check_output(["objdump", "-h", exe], text=True)
    row, = [line.split() for line in headers.splitlines() if line.split()[1:2] == [".rodata"]]
    size, start, _, offset = [int(k, 16) for k in row[2:6]]
    data = exe.read_bytes()[offset:offset+size]
    token = bytes([len(tag)]) + tag
    if data.count(token) != 1:
        raise ValueError(f"expected the source name {tag!r} once in .rodata")
    return start + data.index(token)


def normalize(line, location):
    # A different temporary Bazel directory changes the source string's
    # location. Retain the destination register and every other operand.
    load = re.fullmatch(r"lea\s+-?0x[0-9a-f]+\(%rip\),(%\w+)\s+# ([0-9a-f]+) <[^>]+>", line)
    if load and int(load[2], 16) == location:
        return f"lea SOURCE(%rip),{load[1]}"
    return line


def instructions(exe, source=None):
    listing = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", exe], text=True)
    results = {}
    kernels = {}
    for bits, reg in [(128, "%xmm"), (256, "%ymm")]:
        for name in ["observe", "store", "aggregate", "first", "arithmetic", "accumulate"]:
            key = f"{name}{bits}"
            matches = re.findall(rf"^[0-9a-f]+ <[^>\n]*{key}[^>\n]*>:\n((?:[ \t].*\n)+)", listing, re.M)
            if len(matches) != 1:
                raise ValueError(f"expected one body for {key}, got {len(matches)}")
            lines = [line.split(":", 1)[1].strip() for line in matches[0].splitlines()]
            # Break ties between equal mnemonic counts by comparing operands,
            # order and loop bodies too, allowing a relocated source string.
            body = "\n".join(normalize(line, source) for line in lines)
            kernels[key] = sha256(body.encode()).hexdigest()
            masks = [line for line in lines if line.startswith("vpmovmskb")]
            if name in ("first", "aggregate"):
                if (not masks or any(reg not in line for line in masks)
                        or not any(line.startswith("vpcmpeqb") and reg in line for line in lines)):
                    raise ValueError(f"missing full-width loop for {key}\n{matches[0]}")
                results[key] = {"mask_register_bits": bits, "mask_instructions": len(masks)}
                continue
            ops = []
            for line in lines:
                op = line.split()[0]
                if op.startswith(("j", "call", "loop")):
                    raise ValueError(f"unexpected branch or call for {key}\n{matches[0]}")
                ops.append(op)
                if op.startswith("ret"):
                    break
            if not ops or not ops[-1].startswith("ret"):
                raise ValueError(f"missing return for {key}\n{matches[0]}")
            # A leaf byte comparison can be split by the stock selector.
            # Distinguish that from the loop case and from scalar fallback.
            if name in ("arithmetic", "accumulate"):
                results[key] = arithmetic(name, bits, lines[:len(ops)])
            elif name == "observe":
                split = bits == 256 and len(masks) == 4 and all("%xmm" in line for line in masks)
                full = len(masks) == 2 and all(reg in line for line in masks)
                count = 2 if split else 1
                if (not (split or full) or ops.count("vpcmpgtb") != count
                        or ops.count("vpcmpeqb") != count or "vpbroadcastb" not in ops):
                    raise ValueError(f"unexpected comparison code shape for {key}\n{matches[0]}")
                results[key] = {"mask_register_bits": 128 if split else bits, "split": split, "ops": ops}
            else:
                if not any(line.startswith(("vpand", "vandps", "vandpd")) and reg in line for line in lines):
                    raise ValueError(f"unexpected bitwise code shape for {key}\n{matches[0]}")
                results[key] = {"ops": ops}
    return results, kernels


def rust_dialect_copy(folder, label, headers=frozenset({"lib.rt", "access.rt"})):
    """Change just the chosen dialect headers, keeping contracts and proofs."""
    clone = shutil.copytree(package(label, "rt_simd"), folder / "rt_simd")
    modules = sorted((clone / "src").rglob("*.rt"))
    if modules != [clone / "src/access.rt", clone / "src/lib.rt"]:
        raise ValueError("unexpected SIMD source tree")
    if not headers or not headers <= {m.name for m in modules}:
        raise ValueError("invalid SIMD dialect selection")
    for module in modules:
        src = module.read_bytes()
        if b"#![dialect(" in src:
            raise ValueError("expected native SIMD modules")
        if module.name in headers:
            module.write_bytes(b"#![dialect(Rust)]\n" + src)
    return f"//{folder.name}/rt_simd", tree_hash(clone)


def prove(label):
    result = bazel(label, check=False)
    package_dir = WORKSPACE / "bazel-bin" / label[2:]
    if result.returncode or not (package_dir / "rt_simd.theorem").stat().st_size:
        raise RuntimeError(f"missing SIMD theorem for {label}\n{result.stderr}")


def main(run):
    flags = [line.split() for line in Path("/proc/cpuinfo").read_text().splitlines()
             if line.startswith("flags")]
    if not flags or not all("avx2" in row for row in flags):
        raise RuntimeError("the Rattle x86-64 toolchain requires AVX2")
    label, _ = dependency(run)
    body = program()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="operations_") as stage,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="dialect_simd_") as control):
        alternate, stamp = rust_dialect_copy(Path(control), label)
        rust = Path(tmp) / "control"
        code = rust.with_suffix(".rs")
        code.write_text("use core::arch::x86_64::*;\n" + body)
        subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O", "-Ctarget-feature=+avx2",
                        code, "-o", rust], check=True)
        # The helper's strict theorem is required even when the raw-pointer
        # driver cannot establish all preconditions.
        prove(label)
        prove(alternate)
        client = ("use rt_simd::x86_64::*;\n" + body).encode()
        rattle, proved = binary(Path(stage), "vector_ops", client, [label])
        dialect, second = binary(Path(control), "vector_ops", client, [alternate])
        observations = {}
        kernels = {}
        for name, exe in [("rust", rust), ("rattle", rattle), ("rust_dialect", dialect)]:
            for _ in range(2):
                result = subprocess.run([exe], check=True, capture_output=True)
                if result.stdout != b"128 65536\n256 65536\n" * 2 or result.stderr:
                    raise ValueError(f"unexpected vector observation from {exe}")
            observations[name], kernels[name] = instructions(exe, None if name == "rust" else source_address(exe))
        if dependency(run)[0] != label or tree_hash(Path(control) / "rt_simd") != stamp:
            raise ValueError("generated inputs changed")
        if observations["rattle"] != observations["rust_dialect"]:
            raise ValueError("dialect changed the observed vector operations")
        changed = [k for k, v in kernels["rattle"].items() if kernels["rust_dialect"][k] != v]
        if changed:
            raise ValueError(f"different SIMD kernels in the two dialects: {changed}")
        print(json.dumps(dict(label=label, pairs_per_width=65536, repetitions=2, cpu="avx2",
                              arithmetic_blocks_per_width=256, controls_per_block=256,
                              instructions=observations, body=sha256(body.encode()).hexdigest(),
                              library_theorem=True, client_verdict=proved,
                              rust_dialect=dict(input=stamp, library_theorem=True,
                                                client_verdict=second, matching_kernels=kernels["rattle"]))))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
