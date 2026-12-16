"""Check raw grouped archive links and compiler MIR against published ELF bytes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

from dyn_publish import fixtures
from link_probe import HERE


def matrix(linker, root):
    obj, link = fixtures(linker, root)
    obj("m", ".data\n.globl m\n.hidden m\nm: .quad foo,foo-3,n,extra\n")
    obj("extra", ".data\n.globl extra\n.hidden extra\nextra: .quad foo+7\n")
    obj("dead", ".data\n.globl dead\n.hidden dead\ndead: .quad lost\n")
    for name in ["m", "n"]:
        for thin in [False, True]:
            archive = name+(".thin.a" if thin else ".a")
            subprocess.run(["ar", "crsT" if thin else "crs", archive, name+".o", "dead.o"],
                           check=True, cwd=root)
    cases = []
    commands = []
    snapshots = {}
    for mode, order, thin, report, policy in itertools.product(
            ["ld.bfd", "ld.lld"], ["mn", "nm"], ["", "mn", "m", "n"], [False, True], range(3)):
        libs = [k+".so" for k in ("fabl" if policy != 2 else "labf")]
        needed = policy != 1
        base = 0x7000 if policy == 2 else None
        flags = ["--flavor", mode, "--gc-sections", "--as-needed" if needed else "--no-as-needed"]
        if report:
            flags.append("--why-extract=why")
        if base:
            flags.append(f"--section-start=.data={base:#x}")
        roots = ["entry.o", "extra.o"]
        archives = [k+(".thin.a" if k in thin else ".a") for k in order]
        grouped = order == "nm" or policy == 1
        groups = [archives] if grouped else [[a] for a in archives]
        args = ["--start-group", *archives, "--end-group"] if grouped else archives
        output = f"combined{len(cases)}.so"
        # The checker reads a single inventory. No effective flags, archive
        # partitions, input roles or output name are supplied separately.
        inventory = roots + archives + libs + (["m.o", "n.o", "dead.o"] if thin else [])
        for name in inventory:
            if name not in snapshots:
                snapshots[name] = (root / name).read_bytes()
        argv = link(output, *flags, *roots, *args, *libs)
        commands.append(dict(argv=argv, files=sorted(inventory)))
        cases.append(dict(output=output, roots=roots, groups=groups, libraries=libs,
                          externals=["m.o", "n.o", "dead.o"] if thin else [],
                          forced=[], lld=mode == "ld.lld", whole=False, report=report,
                          start=base, asNeeded=needed))
    for name, data in snapshots.items():
        if (root / name).read_bytes() != data:
            raise ValueError(f"input changed during command capture: {name}")
    manifest = root / "links.json"
    manifest.write_text(json.dumps(cases))
    (root / "commands.json").write_text(json.dumps(commands))
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--linker", type=Path, help="build and check the regression matrix")
    options.add_argument("--verify", type=Path, help="verify the links described by a JSON array")
    options.add_argument("--commands", type=Path, help="verify captured argv and a flat file inventory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        mir = root / "loader.mir"
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-layout-dyn-loader",
                        "--", "--emit=mir="+str(mir)], cwd=HERE.parent, check=True)

        def replay(module, path, mode):
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / module,
                            mir, path, mode], cwd=path.parent, check=True)

        if args.commands:
            replay("DynInvocationReplay.lean", args.commands.resolve(), "verify")
        elif args.verify:
            replay("DynProofReplay.lean", args.verify.resolve(), "verify")
        else:
            manifest = matrix(args.linker.resolve(), root)
            # Both readers use the same immutable fixtures. Join the worker
            # even on failure before the temporary directory is removed.
            with ThreadPoolExecutor(max_workers=1) as pool:
                prediction = pool.submit(replay, "DynInvocationReplay.lean", root / "commands.json", "matrix")
                replay("DynProofReplay.lean", manifest, "matrix")
                prediction.result()


if __name__ == "__main__":
    main()
