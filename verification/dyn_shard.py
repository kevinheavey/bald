"""Replay sharded merge decisions, section bytes and symbol addresses."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from lean_replay import lean_command
from link_observed_build import rebuild
from link_probe import HERE, artifacts


PINS = ['d4484a99fc2fb01ef20e3b09', '9e0510446652afc9832af9bf', '44ec49f592a1b97bd4ca19de']
GROW = {"fast": "700b691cb721f58f4dade48a", "exact": "289535e3048d2e10e61a9d7c"}
LOOKUPS = {'fast': 'ebb09f33052504cfb3458ce2', 'exact': '7e88289a1191a4923f6e1027'}


def bodies(mir):
    names = [r"fn shard_of\(", r"const DEDUP_OWNED:", r"fn dedup_result\(", r"fn long_table::[^\n]+::get_or_insert\("]
    return [re.search("^"+name+r".*?^}", mir, re.M | re.S)[0] for name in names]


def blocks_of(body):
    return {int(n): b.strip() for n, b in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.S | re.M)}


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


def project(mode, shard, owner, result, lookup):
    def extract(pattern, src):
        return re.search(pattern, src)[1]

    shift = extract(r"Shr\(copy _1, const (\d+)_i32", shard)
    amount = extract(r"SubWithOverflow\(const SHARDS, const (\d+)_usize", shard)
    assert "_0 = BitAnd(move _2, move _6)" in shard
    tag = extract(r"Shl\(const 1_u32, const (\d+)_i32", owner)
    assert "_0 = BitOr(move _6, move _7)" in result
    blocks = {str(n): b for n, b in blocks_of(lookup).items()}
    # Bind the occupied-slot branches to the operands in the two builds.
    inputs = {"const CHECK_ALIGN": "strict"}
    aligned = "off &&& (a-1) == 0"
    if mode == "exact":
        assert "_66 = copy ((*_62).0: u64);" in blocks["26"]
        assert "_65 = Eq(move _66, copy _6);" in blocks["26"]
        assert "_70 = copy ((*_62).2: u32);" in blocks["28"]
        assert "_72 = SubWithOverflow(copy _4, const 1_u64);" in blocks["28"]
        assert "_68 = BitAnd(move _69, move _71);" in blocks["29"]
        assert "_67 = Eq(move _68, const 0_u64);" in blocks["29"]
        assert "_74 = &((*_62).1: &[u8]);" in blocks["30"] and "_75 = &_3;" in blocks["30"]
        assert "_73 = <&[u8] as PartialEq>::eq(move _74, move _75)" in blocks["30"]
        assert "_77 = copy ((*_62).2: u32);" in blocks["32"]
        inputs.update({"move _65": "same", "move _67": aligned, "move _73": "left == right"})
        signature = "hit (same strict : Bool) (off a : Nat) (left right : List Nat)"
    else:
        # Only occupied slots may be read. Insertion writes the slot before setting its bit.
        assert "_14 = Eq(move _15, const 0_u64);" in blocks["7"]
        assert "switchInt(move _14) -> [0: bb26, otherwise: bb8]" in blocks["7"]
        assert "MaybeUninit::<Slot>::write(copy _47, move _50) -> [return: bb20" in blocks["19"]
        assert "(*_59) = BitOr(copy (*_59), move _54);" in blocks["24"]
        assert "_65 = MaybeUninit::<Slot>::assume_init_ref(copy _66) -> [return: bb28" in blocks["27"]
        assert "_70 = copy ((*_65).0: u64);" in blocks["28"]
        assert "_69 = Eq(move _70, copy _6);" in blocks["28"]
        assert "_72 = copy ((*_65).1: u64);" in blocks["29"]
        assert "_71 = Eq(move _72, copy _7);" in blocks["29"]
        assert "_75 = copy ((*_65).2: u32);" in blocks["30"]
        assert "_74 = move _75 as usize (IntToInt);" in blocks["30"]
        assert "_76 = PtrMetadata(copy _3);" in blocks["30"]
        assert "_73 = Eq(move _74, move _76);" in blocks["30"]
        assert "_80 = copy ((*_65).3: u32);" in blocks["32"]
        assert "_82 = SubWithOverflow(copy _4, const 1_u64);" in blocks["32"]
        assert "_78 = BitAnd(move _79, move _81);" in blocks["33"]
        assert "_77 = Eq(move _78, const 0_u64);" in blocks["33"]
        assert "_84 = copy ((*_65).3: u32);" in blocks["34"]
        inputs.update({"move _69": "primary", "move _71": "secondary", "move _73": "length", "move _77": aligned})
        signature = "fastHit (primary secondary length strict : Bool) (off a : Nat)"
    start, hit, miss = ("26", "32", "33") if mode == "exact" else ("28", "34", "35")
    assert [n for n, b in blocks.items() if re.search(r"_0 = .*const false\);", b)] == [hit]

    def emit(n):
        if n == hit:
            return "true"
        if n == miss:
            return "false"
        if cond := re.search(r"switchInt\((.+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", blocks[n]):
            return f"(if {inputs[cond[1]]} then {emit(cond[3])} else {emit(cond[2])})"
        return emit(extract(r"(?:success|return): bb(\d+)", blocks[n]))

    common = f"""def shard (n h : Nat) := (h >>> {shift}) &&& (n-{amount})
def word (off : Nat) (owned : Bool) := off ||| (if owned then 2^{tag} else 0)
"""
    return common, f"def {signature} : Bool :=\n  {emit(start)}\nend Mir", inputs


def cargo_env(root):
    if root == HERE.parent:
        return os.environ
    return dict(os.environ, CARGO_TARGET_DIR=str(root / "target"))


def check_mir(tmp, mode, root):
    path = tmp / (mode + ".mir")
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-layout-bin-merge-core",
                    "--", "--emit=mir="+str(path)], cwd=root, env=cargo_env(root), check=True)
    mir = path.read_text()
    functions = bodies(mir)
    grow = re.search(r"^fn long_table::[^\n]+::grow\(.*?^}", mir, re.M | re.S)[0]
    assert hashlib.sha256(grow.partition("\n")[2].encode()).hexdigest()[:24] == GROW[mode]
    # Exclude source location lines in the impl header.
    pins = [hashlib.sha256(f.partition("\n")[2].encode()).hexdigest()[:24] for f in functions]
    assert pins == PINS + [LOOKUPS[mode]], f"shard/word/probing MIR changed: {pins}"
    common, expected, inputs = project(mode, *functions)
    assert common in (HERE / "DynShard.lean").read_text(), "stale shard or ownership projection"
    module = "DynFastProbe" if mode == "fast" else "DynShard"
    assert expected in (HERE / (module + ".lean")).read_text(), f"stale {mode} projection"
    lookup = functions[-1]
    for operand in inputs:
        pattern = r"switchInt\(" + re.escape(operand) + r"\) -> \[0: bb(\d+), otherwise: bb(\d+)\]"
        m, = re.finditer(pattern, lookup)
        altered = lookup[:m.start(1)] + m[2] + ", otherwise: bb" + m[1] + lookup[m.end(2):]
        assert project(mode, *functions[:-1], altered)[1] != expected
    print(f"Shard MIR ({mode}): 5 definitions, {len(inputs)} switch swaps")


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
        check_mir(tmp, mode, root)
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
