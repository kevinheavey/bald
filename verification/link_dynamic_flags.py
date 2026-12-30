"""ELF loader flags in shared objects, PIEs, startup and dlopen groups."""

import argparse
from contextlib import chdir
from itertools import product
from pathlib import Path
import struct
import tempfile

from dyn_namespace import compare, inspect, simulate
from link_dynamic import sections
from link_dynamic_admission import dlopen, link, status
from link_dynamic_archives import PIE, inputs
from link_dynamic_host_scope import opens
from link_reference_tools import assemble, compare_file, require, run


FLAGS, FLAGS1 = 30, 0x6FFFFFFB
MASKS = {"origin": 0x80, "nodelete": 8, "nodlopen": 0x40}


def dynamic(image):
    off, length = sections(image)[".dynamic"]
    return {tag: p+8 for p in range(off, off+length, 16)
            if (tag := struct.unpack_from("<Q", image, p)[0])}


def bits(path):
    image = Path(path).read_bytes()
    rows = dynamic(image)
    return tuple(struct.unpack_from("<Q", image, rows[k])[0] if k in rows else 0
                 for k in (FLAGS, FLAGS1))


def variants(ref, bald):
    for flavor, pie, now in product(("ld.bfd", "ld.lld"), (False, True), (False, True)):
        args = ["--hash-style=both", "-z", "norelro", "-z", "now" if now else "lazy"]
        args.extend([*PIE, "main-bare.o"] if pie else ["-shared", "-soname", "combined.so"])
        args.extend(["lib-bare.o", "-z", "origin", "-z", "nodelete", "-z", "nodlopen", "-z", "origin"])
        expected = (1+8*now, 0x80+now+0x8000000*pie+(0 if pie and flavor == "ld.bfd" else 0x48))
        commands = [[ref, "--flavor", flavor], [flavor]]
        if bald:
            commands.append([bald, "--flavor", flavor])
        for i, tool in enumerate(commands):
            path = Path(f"combined-{flavor}-{pie}-{now}-{i}")
            run(*tool, "-o", path, *args)
            flags, flags1 = bits(path)
            if pie and i == 0:
                # They mean nothing in a program, and only the reference keeps them for GNU ld.
                flags1 &= ~0x48 if flavor == "ld.bfd" else ~0
            require((flags, flags1) == expected, (tool, args, bits(path), expected))
            compare_file(ref, path, "--flavor", flavor, *args)
            if pie:
                require(status(path.name) == 42, tool)
            else:
                require("cannot be dlopen" in dlopen(path.name), tool)


def policies(ref, tool):
    for flag, mask in MASKS.items():
        name = flag+".so"
        args = ["-z", flag, "-shared", "-soname", name, "lib-bare.o"]
        run(tool, "-o", name, *args)
        require(bits(name) == (int(flag == "origin"), mask), (tool, name, bits(name)))
        app = flag+"-app"
        link(ref, app, *PIE, "main-bare.o", name)
        require(status(app) == 42, app)
        wrapper = "uses-"+name
        run(tool, "-o", wrapper, "-shared", "-soname", wrapper, "-rpath", "$ORIGIN",
            "ptr.o", name)
        files = {p: inspect(p) for p in [name, wrapper]}
        blocked = flag == "nodlopen"
        ops = [["load", name], ["load", wrapper]] if blocked else [
            ["load", wrapper], ["close", wrapper, "1"], ["load", name, "no-load"]]
        trace = compare(files, ops, [], [])
        if blocked:
            require(all(t["event"] == "failed" and not t["frames"] for t in trace), trace)
            link(ref, "plain", *PIE, "main-bare.o", "lib-bare.o")
            for input_file in ["lib-bare.o", "ifunc.o"]:
                plugin = ["-shared", "-soname", "plugin.so", input_file]
                indirect = input_file == "ifunc.o"
                opens(ref, "plain", ["-z", "nodlopen", *plugin], indirect=indirect, failure="cannot be dlopen")
                plugin += ["ptr.o", name]
                opens(ref, "plain", plugin, name, indirect=indirect, failure="cannot be dlopen")
                link(ref, "reused-"+input_file, *plugin)
                opens(ref, app, plugin, name, indirect=indirect)
            # Loading at startup is legal. A later dlopen reuses that mapping.
            ops = [["startup", app], ["load", name], ["close", name, "1"]]
            started, again, closed = simulate([*files, app], ops)
            require(again["event"] == "opened" and not closed["handles"] and
                    closed["frames"][-1]["generation"] == 1 and
                    started["permanent"] == closed["permanent"] == [app], closed)
            run("gcc", "-o", "startup", "-x", "c", "-", "-x", "none", name,
                "-Wl,-rpath,$ORIGIN", "-ldl", source=STARTUP)
            require(status("startup") == 42, "startup NOOPEN reuse")
        elif flag == "nodelete":
            require(trace[1]["permanent"] == [name] and not trace[1]["handles"] and
                    trace[2]["frames"][0]["generation"] == 1, trace)
            compare(files, [["load", name, "no-delete"], ["close", name, "1"]], [], [])
        else:
            require(not trace[1]["frames"] and trace[2]["event"] == "failed", trace)
            trace = compare(files, [["load", name, "no-delete"], ["close", name, "1"]], [], [])
            require(trace[1]["permanent"] == [name], trace)


STARTUP = """
#include <dlfcn.h>
int answer(void);
int main(void) {
    void *h = dlopen("./nodlopen.so", RTLD_NOW);
    if (!h || dlclose(h)) return 1;
    return answer();
}
"""


def changes(ref):
    args = ["-shared", "-soname", "old.so", "lib-bare.o"]
    flags = ["-z", "nodelete", "-z", "origin", "-z", "nodlopen"]
    link(ref, "old.so", *args)
    run(ref, "--repair", "old.so", "-o", "new.so", *args, *flags)
    link(ref, "fresh", *args, *flags)
    require(Path("new.so").read_bytes() == Path("fresh").read_bytes(), "flags and fresh link differ")

    def flip(path, tag, bit):
        data = bytearray(Path(path).read_bytes())
        data[dynamic(data)[tag]] ^= bit
        Path("changed").write_bytes(data)

    # GNU ld can omit DF_ORIGIN with --disable-new-dtags. DF_1_ORIGIN still counts.
    flip("new.so", FLAGS, 1)
    compare_file(ref, "changed", *args, *flags)
    # A file without -z origin cannot add DF_ORIGIN. Use -z now to get a DT_FLAGS entry.
    link(ref, "now.so", *args, "-z", "now")
    flip("now.so", FLAGS, 1)
    compare_file(ref, "changed", *args, "-z", "now", failure="different loader flags")
    for bit in [8, 64, 128, 2]:
        flip("new.so", FLAGS1, bit)
        compare_file(ref, "changed", *args, *flags, failure="link-reference: ")
        compare_file(ref, "changed", *args, *flags, failure="different loader flags")
    simulate(["changed"], [], failure="unsupported dynamic tags")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs()
        variants(ref, bald)
        changes(ref)
        assemble("ifunc", """
.text
.globl choose
.type choose,@gnu_indirect_function
choose: lea implementation(%rip),%rax
ret
.size choose,.-choose
implementation: ret
""")
        assemble("ptr", """
.data
.globl ptr
.type ptr,@object
ptr: .quad answer
.size ptr,.-ptr
""")
        for tool in [ref, "ld.bfd", "ld.lld"] + ([bald] if bald else []):
            with tempfile.TemporaryDirectory(dir=".") as work:
                for name in ["lib-bare.o", "main-bare.o", "ptr.o", "ifunc.o"]:
                    (Path(work)/name).hardlink_to(name)
                with chdir(work):
                    policies(ref, tool)
    print("Matched load flags, startup reuse, transitive NOOPEN, NODELETE retention and publication")


if __name__ == "__main__":
    main()
