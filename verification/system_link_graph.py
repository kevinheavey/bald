"""Compare whole graphs of recorded links with our own: archives, version scripts and libraries of libraries."""

import argparse
from contextlib import chdir
from copy import deepcopy
import itertools
import json
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_program import UNITS, inputs, options
from link_dynamic_scope import execute
from link_reference_tools import assemble, require, run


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


def capture(linker, driver, gc, policy, bind, pack, protection, style):
    setup()
    commands = []
    for name, obj, libs, rt in [("spare.so", "spare.o", [], []), *UNITS]:
        args = options(name, bind, style, protection)
        args[:2] = [gc, policy]
        if pack:
            i = args.index("-rpath")
            args[i:i] = ["-z", "pack-relative-relocs"]
        files = [obj] + ([name+".map"] if name != "app" else [])
        roles = [obj]
        if name == "left.so":
            libs = ["spare.so", *libs]
            # The root needs the regular member, which reaches back
            # into the thin archive. Its .symver requires ordered extraction.
            roles = ["root.o", "--start-group", "left.a", "middle.a", "--end-group"]
            files += ["root.o", "left.a", "middle.a", "unused.o"]
        argv = ["--flavor", driver, "--eh-frame-hdr", "-o", name, *args, *roles, *libs]
        if rt:
            argv.extend(["-rpath-link", "."])
        run(linker, *argv)
        commands.append(dict(argv=argv, files=files))
    execute(Path("app"))
    dropped = driver == "ld.lld" and gc == "--gc-sections" and policy == "--as-needed"
    tags = run("readelf", "-d", "left.so")
    require(("[spare.so]" in tags) != dropped, (driver, gc, policy, tags))
    return commands


def compare(tool, commands, failure=None):
    manifest = Path("commands.json")
    manifest.write_text(json.dumps(commands))
    return run(tool, manifest, failure=failure)


def edits(tool, commands):
    require(compare(tool, commands[:1]).startswith("Compared 1 links"), "one link")
    # A library has to come from its own command.
    short = deepcopy(commands[2:])
    compare(tool, short, "left.so: ")
    short[0]["files"] += ["spare.so", "leaf.so"]
    compare(tool, short, "left.so: a library does not come from an earlier command")
    listed = deepcopy(commands)
    listed[2]["files"].append("leaf.so")
    compare(tool, listed, "leaf.so has to come from its own command")
    compare(tool, commands+commands[:1], "an earlier command has the same output")
    bad = deepcopy(commands)
    bad[0]["argv"][6] = "--bogus"
    compare(tool, bad, "--bogus")
    bad = deepcopy(commands)
    bad[2]["files"].remove("left.o")
    compare(tool, bad, "left.so: ")

    def edit(file, data, msg):
        path = Path(file)
        original = path.read_bytes()
        try:
            path.write_bytes(data)
            compare(tool, commands, msg)
        finally:
            path.write_bytes(original)

    rules = Path("leaf.so.map").read_bytes()
    edit("leaf.so.map", rules.replace(b"VER2", b"VER3"), "leaf.so: ")
    obj = bytearray(Path("left.o").read_bytes())
    place = sections(obj)
    obj[place[".data"][0]+48] ^= 1
    edit("left.o", obj, "left.so: ")
    obj[place[".data"][0]+48] ^= 1
    # A valid input row now asks for a different addend.
    struct.pack_into("<Q", obj, place[".rela.data"][0]+16, 1)
    edit("left.o", obj, "left.so: ")
    image = bytearray(Path("left.so").read_bytes())
    image[sections(image)[".text"][0]+5] ^= 1
    edit("left.so", image, "left.so: ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool", type=Path, help="LinkReferenceSystemGraphMain")
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--all-layouts", action="store_true",
                        help="try every hash, RELRO and relative packing combination on each graph")
    args = parser.parse_args()
    tool, linker = args.tool.resolve(), args.linker.resolve()
    cases = itertools.product(["ld.bfd", "ld.lld"], ["--gc-sections", "--no-gc-sections"],
                              ["--as-needed", "--no-as-needed"], ["lazy", "now"])
    layouts = list(itertools.product([False, True], ["relro", "norelro"], ["both", "gnu", "sysv"]))
    graphs = asked = 0
    mutated, coverage = set(), set()
    with tempfile.TemporaryDirectory() as root:
        for i, (driver, gc, policy, bind) in enumerate(cases):
            # Rotate all layouts through the short suite.
            for layout in layouts if args.all_layouts else [layouts[i % len(layouts)]]:
                with tempfile.TemporaryDirectory(dir=root) as directory, chdir(directory):
                    commands = capture(linker, driver, gc, policy, bind, *layout)
                    words = compare(tool, commands).split()
                    require(words[1] == "5", words)
                    asked += int(words[-2])
                    if driver not in mutated:
                        edits(tool, commands)
                        mutated.add(driver)
                    coverage.add(layout)
                    graphs += 1
    require(coverage == set(layouts), coverage)
    print(f"Compared {graphs} graphs and {graphs*5} links, whose inputs ask for {asked} relocations")


if __name__ == "__main__":
    main()
