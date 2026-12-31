"""Build matched Rust controls for CPU and SIMD release benchmarks."""
import json
from pathlib import Path
import shutil
import subprocess

from verified import TARGET, package, tree_hash


def source_file(tree, name):
    path = tree / name
    if (not path.is_file() or not path.resolve().is_relative_to(tree.resolve())
            or path != path.resolve() or path.suffix != ".rs"):
        raise ValueError(f"invalid rewrite origin {name}")
    return path


def sources(tmp, name, entry, original):
    staged = package(entry["label"], name)
    rewritten = tmp.resolve() / "rewritten"
    shutil.copytree(staged / "src", rewritten)
    # Undo just the two fixed-width facades to recover ordinary Rust.
    edits = {item.get("rule"): item for item in entry["transformations"]}
    tokens = {"attribute": b"", "private macro attribute": b"",
              "constant SSE2 detection": b"true", "std AVX2 detection": b'::rt_cpu::detected!("avx2")'}
    for site in edits["x86-64 target features"]["sites"]:
        location = source_file(rewritten, site["file"])
        code = bytearray(location.read_bytes())
        origin = site["source"].encode()
        at = site["byte"]
        active = code[at:at + len(origin)]
        if at < 0 or active.strip() != tokens[site["kind"]] or len(active) != len(origin):
            raise ValueError(f"changed CPU adaptation {site}")
        code[at:at + len(origin)] = origin
        location.write_bytes(code)
    for item in edits["nominal vector types"]["imports"]:
        location = source_file(rewritten, item["file"])
        code = bytearray(location.read_bytes())
        at = item["byte"]
        before, after = b"use rt_simd   ::x86_64", b"use core::arch::x86_64"
        if at < 0 or len(before) != len(after) or not code.startswith(before, at):
            raise ValueError(f"changed SIMD adaptation {item}")
        code[at:at + len(before)] = after
        location.write_bytes(code)
    for path in rewritten.rglob("*.rs"):
        if b"rt_cpu::" in path.read_bytes() or b"rt_simd " in path.read_bytes():
            raise ValueError(f"unaccounted helper {path}")
    return {"original": original, "rewritten": rewritten}


def controls(tmp, name, variants, selected, tests, bench, check, layouts=None):
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    rustc = Path(sysroot) / "bin/rustc"
    flags = [rustc, "--target", TARGET, "-Copt-level=3", "-Ccodegen-units=1", "-Cdebug-assertions=no",
             "-Coverflow-checks=no", "-Cembed-bitcode=yes", "-Cpanic=unwind"]
    programs = {}
    for key, src in variants.items():
        dest = tmp / ("rust-" + key)
        dest.mkdir()
        lib = dest / f"lib{name}.rlib"
        args = [*flags, "--edition=2021", "--crate-type=rlib", f"--crate-name={name}", "--cap-lints=allow",
                "-Cdebuginfo=line-tables-only"]
        for feature in selected["features"]:
            args += ["--cfg", f'feature="{feature}"']
        subprocess.run([*args, src / "lib.rs", "-o", lib], check=True)
        client = [*flags, "--edition=2024", "-Clto=thin", "--extern", f"{name}={lib}", "-"]
        subprocess.run([*client, "-o", dest / "tests"], input=tests, check=True)
        check([dest / "tests"])
        for suffix, extra in (layouts or {"": []}).items():
            programs[key + suffix] = dest / ("bench" + suffix)
            subprocess.run([*client, "-o", programs[key + suffix], *extra], input=bench, check=True)
    print(json.dumps({"source_sha256": {k: tree_hash(v) for k, v in variants.items()},
                      "control": "same rustc options before and after source changes except CPU and SIMD facades"}))
    return programs
