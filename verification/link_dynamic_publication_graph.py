"""Replay captured provider graphs with actual archives, version scripts and retention MIR."""

import argparse
from contextlib import chdir
from copy import deepcopy
import itertools
import json
from pathlib import Path
import shutil
import struct
import tempfile

from lean_replay import lean_command
from link_dynamic import sections
from link_dynamic_program import UNITS, inputs, options
from link_dynamic_scope import execute
from link_reference_tools import assemble, require, run
from proof_mir import emit_mir


def table(name, target, hidden=False):
    return f"""
.data
.globl {name}
{'.hidden '+name if hidden else ''}
.type {name},@object
{name}: .quad {target}
.size {name},.-{name}
"""


def setup():
    inputs("gcc")
    assemble("spare", """
.text
.globl spare
.type spare,@function
spare: mov $101,%eax; ret
.size spare,.-spare
""")
    Path("spare.so.map").write_text("SPARE { global: spare; };")
    assemble("root", table("anchor", "intermediate")+"""
.section .text.unused,"ax"
.hidden dead
.globl dead
.type dead,@function
dead: jmp spare@PLT
.size dead,.-dead
""")
    assemble("middle", table("intermediate", "calc", True))
    assemble("unused", table("unused", "missing", True))
    Path("left.so.map").write_text("LEFT { global: anchor; calc; prev; ptr; n; scratch; };")
    run("ar", "crsT", "left.a", "left.o", "unused.o")
    run("ar", "crs", "middle.a", "middle.o", "unused.o")


def capture(ref, bald, driver, gc, policy, bind, pack, protection, style):
    setup()
    commands = []
    previous = []
    refdir = Path("reference")
    refdir.mkdir()
    for name, obj, libs, rt in [("spare.so", "spare.o", [], []), *UNITS]:
        args = options(name, bind, style, protection)
        args[:2] = [gc, policy]
        if pack:
            i = args.index("-rpath")
            args[i:i] = ["-z", "pack-relative-relocs"]
        files = [obj] + ([name+".map"] if name != "app" else [])
        objects = roles = [obj]
        if name == "left.so":
            libs = ["spare.so", *libs]
            roles = ["root.o", "--start-group", "left.a", "middle.a", "--end-group"]
            files += ["root.o", "left.a", "middle.a", "unused.o"]
            # The root needs the regular member, which reaches back
            # into the thin archive. Its .symver requires ordered extraction.
            objects = ["root.o", "middle.o", "left.o"]
        argv = ["--flavor", driver, "--eh-frame-hdr", "-o", name, *args, *roles, *libs]
        if rt:
            argv.extend(["-rpath-link", "."])
        run(bald, *argv)
        reference = "lean-"+name
        runtime = ["lean-"+n for n in previous if n not in libs]
        extra = ["--runtime", *runtime] if runtime else []
        run(ref, "--flavor", driver, "-o", reference, *args, *objects, *["lean-"+n for n in libs], *extra)
        shutil.copy(reference, refdir/name)
        previous.insert(0, name)
        commands.append(dict(argv=argv, files=files, reference=reference))
    for path in [Path("."), refdir]:
        execute(path/"app")
        dropped = driver == "ld.lld" and gc == "--gc-sections" and policy == "--as-needed"
        tags = run("readelf", "-d", path/"left.so")
        require(("[spare.so]" in tags) != dropped, (driver, gc, policy, tags))
    return commands


def replay(mir, commands, failure=None):
    manifest = Path("commands.json")
    manifest.write_text(json.dumps(commands))
    return run(*lean_command("LinkReferenceDynamicCaptureReplay"), mir, manifest, failure=failure)


def edits(mir, commands):
    leaf = replay(mir, commands[:1])
    require(leaf.strip() == "Checked 1 publication and 0 original relocation occurrences", leaf)
    # No external library snapshot may substitute for a missing command.
    short = deepcopy(commands[2:])
    replay(mir, short, "missing input spare.so")
    short[0]["files"] += ["spare.so", "leaf.so"]
    replay(mir, short, "DSOs must come from the command graph")
    replay(mir, commands + commands[:1], "reused output")
    bad = deepcopy(commands)
    bad[0]["argv"][6] = "--bogus"
    replay(mir, bad, "expected retention policy")
    bad = deepcopy(commands)
    bad[1]["reference"] = "lean-left.so"
    replay(mir, bad, "standalone reference differs")
    bad = deepcopy(commands)
    bad[2]["files"].remove("left.o")
    replay(mir, bad, "left.so:")
    bad = Path("bad.mir")
    bad.write_text("")
    replay(bad, commands, "retention MIR differs")

    def edit(file, data, msg):
        path = Path(file)
        original = path.read_bytes()
        try:
            path.write_bytes(data)
            replay(mir, commands, msg)
        finally:
            path.write_bytes(original)

    rules = Path("leaf.so.map").read_bytes()
    edit("leaf.so.map", rules.replace(b"VER2", b"VER3"), "leaf.so:")
    obj = bytearray(Path("left.o").read_bytes())
    table = sections(obj)
    obj[table[".data"][0]+48] ^= 1
    edit("left.o", obj, "different contribution")
    obj[table[".data"][0]+48] ^= 1
    # A valid input row now requests a different addend. The symbols,
    # archive map and normalized dependency names are unchanged.
    struct.pack_into("<Q", obj, table[".rela.data"][0]+16, 1)
    edit("left.o", obj, "dynamic scope bindings differ")
    image = bytearray(Path("left.so").read_bytes())
    image[sections(image)[".text"][0]+5] ^= 1
    edit("left.so", image, "left.so:")
    stripped = [dict(argv=c["argv"], files=c["files"]) for c in commands]
    require(replay(mir, stripped) == replay(mir, commands), "commands without reference paths")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", nargs="?", type=Path)
    parser.add_argument("--bald", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--commands", type=Path, help="verify an existing topologically ordered capture")
    mode.add_argument("--all-layouts", action="store_true",
                      help="try every hash, RELRO and relative packing combination on each command graph")
    args = parser.parse_args()
    if args.commands:
        if args.reference or args.bald:
            parser.error("--commands takes no linker arguments")
        path = args.commands.resolve()
    else:
        if not args.reference or not args.bald:
            parser.error("the test matrix requires the reference linker and --bald")
        ref, bald = args.reference.resolve(), args.bald.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        mir = root/"retention.mir"
        emit_mir("bald-layout-dyn-loader", mir)
        if args.commands:
            with chdir(path.parent):
                print(run(*lean_command("LinkReferenceDynamicCaptureReplay"), mir, path.name).strip())
            return
        cases = itertools.product(["ld.bfd", "ld.lld"], ["--gc-sections", "--no-gc-sections"],
                                  ["--as-needed", "--no-as-needed"], ["lazy", "now"])
        layouts = list(itertools.product([False, True], ["relro", "norelro"], ["both", "gnu", "sysv"]))
        graphs = uses = 0
        mutated = set()
        coverage = set()
        for i, (driver, gc, policy, bind) in enumerate(cases):
            # Rotate all twelve layouts through the short suite. The full
            # suite takes their product with the sixteen command graphs.
            selected = layouts if args.all_layouts else [layouts[i % len(layouts)]]
            for layout in selected:
                with tempfile.TemporaryDirectory(dir=root) as directory, chdir(directory):
                    commands = capture(ref, bald, driver, gc, policy, bind, *layout)
                    n = 18 if gc == "--gc-sections" else 19
                    message = replay(mir, commands)
                    expected_message = f"Checked 5 publications and {n} original relocation occurrences"
                    require(message.strip() == expected_message, (driver, gc, policy, bind, layout, message))
                    if driver not in mutated:
                        edits(mir, commands)
                        mutated.add(driver)
                    coverage.add(layout)
                    graphs += 1
                    uses += n
        expected = (192, 3552) if args.all_layouts else (16, 296)
        require(coverage == set(layouts) and (graphs, uses) == expected, (coverage, graphs, uses))
        print(f"Replayed {graphs} command graphs, {graphs*5} publications and {uses} input relocations")


if __name__ == "__main__":
    main()
