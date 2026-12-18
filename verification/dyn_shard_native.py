"""Replay sharded merge decisions, section bytes and symbol addresses."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from lean_replay import lean_command
from link_observed_build import rebuild
from link_probe import HERE, artifacts


def oracle(tmp):
    # Build in an isolated workspace. Never patch the user's sources or
    # replace the production executable in their Cargo target directory.
    root = tmp / "oracle"
    root.mkdir()
    for name in ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"]:
        shutil.copyfile(HERE.parent / name, root / name)
    for name in [".cargo", "assets", "third-party", "scripts"]:
        (root / name).symlink_to(HERE.parent / name, target_is_directory=True)
    shutil.copytree(HERE.parent / "crates", root / "crates", symlinks=True)
    shutil.copyfile(HERE / "dyn_shard_exact.rs", root / "crates/bald-layout-bin-merge-core/src/long_table.rs")
    return root


def cargo_env(root):
    if root == HERE.parent:
        return os.environ
    return dict(os.environ, CARGO_TARGET_DIR=str(root / "target"))


def probe(tmp, mode, root):
    cargo = subprocess.run(["cargo", "build", "--locked", "--lib", "-p", "bald-layout-bin-merge-core",
                            "--message-format=json-render-diagnostics"], cwd=root, env=cargo_env(root), check=True,
                           text=True, stdout=subprocess.PIPE)
    events = [e for e in map(json.loads, cargo.stdout.splitlines()) if e["reason"] == "compiler-artifact"]
    name = "bald_layout_bin_merge_core"
    libs, deps = artifacts({name, "bald_parallel_write", "hashbrown", "rustc_hash"}, events=events, consumer=name)
    args = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    if mode == "exact":
        args += ["--cfg", "exact_oracle"]
    for lib, path in libs.items():
        args.extend(["--extern", f"{lib}={path}"])
    subprocess.run([*args, HERE / "dyn_shard_probe.rs", "-o", tmp / "probe"], check=True)
    with (tmp / mode).open("w") as output:
        subprocess.run([tmp / "probe"], stdout=output, check=True)


def links(tmp, linker, exact_linker):
    def assemble(name, source):
        subprocess.run(["as", "--64", "-o", name], text=True, input=source, cwd=tmp, check=True)

    # Cross the 8192-section parallel threshold without adding live sections.
    assemble("filler.o", "".join(f'.section .pad{i},"e",@progbits\n.byte 1\n' for i in range(8200)))
    for i in range(6):
        src = []
        for j, align in enumerate([1, 1 << (i % 5 + 1), 1, 2]):
            name = f"x{i}_{j}"
            src.append(f'.section .data.{name},"aw",@progbits\n.balign {align}\n'
                       f'.globl {name}\n{name}: .byte {1+i*4+j}\n')
        src.append('.section .rodata.cst4,"aM",@progbits,4\n.balign 4\n')
        for j in range(37):
            name = f"c{i}_{j}"
            src.append(f".globl {name}\n{name}: .long {(i*19+j)%91+1}\n")
        assemble(f"f{i}.o", "".join(src))
    # Cross the 65536-fragment and 8 MiB thresholds independently.
    for length in [8, 128]:
        (tmp / "debug").write_bytes((b"x"*(length-1)+b"\0")*65537)
        assemble(f"d{length}.o", '.section .debug_str,"MS",@progbits,1\n.incbin "debug"\n')
    cases = []
    for mode, threads, size in itertools.product(["ld.lld", "ld.bfd"], [1, 4], [0, 1, 8, 128]):
        name = f"image{len(cases)}"
        cmd = [linker, "--flavor", mode, "--no-fork", f"--threads={threads}", "-shared", "-o", name]
        cmd += [f"f{i}.o" for i in range(6)]
        if size:
            cmd.append("filler.o")
        if size > 1:
            cmd.append(f"d{size}.o")
        subprocess.run(cmd, cwd=tmp, check=True)
        if exact_linker:
            output = (tmp / name).read_bytes()
            (tmp / name).unlink()
            subprocess.run([exact_linker, *cmd[1:]], cwd=tmp, check=True)
            if output != (tmp / name).read_bytes():
                raise ValueError(f"fast and exact builds differ on {mode}, {threads} workers, size {size}")
        cases.append(f"{name} {size}")
    if exact_linker:
        print(f"Merge builds: {len(cases)} byte-identical ELF pairs")
    (tmp / "cases").write_text("\n".join(cases)+"\n")


def replay(tmp, ref, linker, exact=None, build_exact=False):
    for mode, root in [("fast", HERE.parent), ("exact", ref)]:
        probe(tmp, mode, root)
    if build_exact and os.environ.get("BALD_ELF_ARTIFACTS"):
        crate = "bald-layout-bin-merge-core"
        exact = rebuild(tmp, {crate: ref / "crates" / crate / "src"})
    elif build_exact:
        target = ref / "target"
        subprocess.run(["cargo", "build", "--locked", "-p", "bald-elf", "--no-default-features",
                        "--target-dir", target], cwd=ref, check=True)
        exact = target / "debug/bald-elf"
    links(tmp, linker, exact)
    subprocess.run([*lean_command("DynShardReplay"), str(tmp)],
                   check=True, cwd=HERE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    compare = parser.add_mutually_exclusive_group()
    compare.add_argument("--exact-linker", type=Path, help="compare with a previously built byte-exact linker")
    compare.add_argument("--build-exact", action="store_true", help="build and compare an isolated byte-exact linker")
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    exact = args.exact_linker.resolve(strict=True) if args.exact_linker else None
    if exact and linker.samefile(exact):
        parser.error("the two linker paths refer to the same file")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        ref = oracle(tmp)
        replay(tmp, ref, linker, exact, args.build_exact)
