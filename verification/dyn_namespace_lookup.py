"""Compare explicit handle, RTLD_DEFAULT and RTLD_NEXT searches with glibc."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from dyn_namespace import API, CALLS, CODES, call, close, compare, data, functions, inspect, load, simulate
from link_dynamic_unique import unique
from link_dynamic_versions import PROVIDER
from link_reference_tools import assemble, require, run


# The real call instruction supplies glibc's caller PC. Both ABI
# variants accept the same wrapper, with an unused final argument for dlsym.
WRAPPER = """
.text
.globl ns4_query
.type ns4_query,@function
ns4_query:
    sub $8,%rsp
    mov %rdi,%rax
    mov %rsi,%rdi
    mov %rdx,%rsi
    mov %rcx,%rdx
    call *%rax
    add $8,%rsp
    ret
.size ns4_query,.-ns4_query
"""
DEFAULT = "RTLD_DEFAULT"
NEXT = "RTLD_NEXT"


def images(tool, ref):
    files = {}

    def link(tag, body, deps=(), version=None, extra=(), flags=(), runtime=()):
        name = tag+".so"
        args = ["--hash-style=both", "-z", "relro", "-z", "lazy", "-rpath", "$ORIGIN",
                "--no-as-needed", "-shared", "-soname", name]
        if version:
            path = Path(tag+".map")
            path.write_text(version)
            args += ["--version-script", path]
        inputs = [assemble(tag, WRAPPER+body), *extra, *(x+".so" for x in deps)]
        if runtime and tool == ref:
            inputs += ["--runtime", *(x+".so" for x in runtime)]
        run(tool, "-o", name, *flags, *args, *inputs)
        files[name] = inspect(name)

    for tag in ("red", "blue", "weak"):
        link(tag, functions(CODES[tag], tag == "weak")+data("ns4_word", CODES[tag]))
    link("variants", PROVIDER.replace(",op@", ",ns4_op@").replace(",offset@", ",ns4_offset@"),
         version="API_1 {}; API_2 {} API_1;")
    link("hub", CALLS, ("red", "blue", "variants"))
    link("pair", "", ("red", "blue"))
    link("wrap", "", ("pair",), runtime=("red", "blue"))
    link("mix", "", ("red", "pair", "blue"))
    link("hood", "", ("hub", "pair"), runtime=("red", "blue", "variants"))
    link("wings", "", ("wrap", "blue"), runtime=("pair", "red"))
    link("across", "", ("blue", "wrap"), runtime=("pair", "red"))
    link("caller", "")
    for tag, flags in [("bound", ["-Bsymbolic"]), ("partial", ["-Bsymbolic-functions"])]:
        link(tag, functions(80, False)+data("ns4_word", 80), ("red",),
             "LOCAL { global: ns4_alpha; ns4_beta; ns4_word; };", flags=flags)
    link("boundweak", functions(90, True), ("red",), flags=["-Bsymbolic"])
    for tag, n in (("first", 91), ("second", 92)):
        link(tag, "", extra=[unique(tag+"-data", n, reference=False)])
    return files


def query(mode, tag, gen, name=API[0], version=None):
    args = [mode, tag+".so", str(gen), name]
    return ["dlvsym", *args, version] if version is not None else ["dlsym", *args]


def exercise(files):
    ops = [load("blue", "global"), load("hub"), query("handle", "hub", 2),
           query(DEFAULT, "hub", 2), query(NEXT, "hub", 2), query(NEXT, "red", 2),
           query(NEXT, "blue", 1), query("handle", "hub", 2, "ns4_word"),
           query(NEXT, "red", 2, "ns4_word"), query(DEFAULT, "hub", 2, "absent_ns4"),
           call(files, "hub", 2, 0), query("handle", "hub", 2),
           call(files, "hub", 2, 0), close("blue", 1), close("hub", 2)]
    trace = compare(files, ops, [], [71, 71])
    require([x["owner"] for x in trace[2:7]] == ["red.so", "blue.so", "red.so", "blue.so", None], trace)
    require(not trace[-1]["frames"], trace[-1])

    ops = [load("hub")]
    for name in ("ns4_op", "ns4_offset"):
        for mode, tag in (("handle", "hub"), (DEFAULT, "red"), (NEXT, "blue")):
            ops += [query(mode, tag, 1, name, v) for v in (None, "API_1", "API_2", "bad")]
    ops += [query("handle", "hub", 1, API[0], "ANY"), close("hub", 1)]
    trace = compare(files, ops, [], [])
    for i in range(1, 25, 4):
        new, old, explicit, miss = trace[i:i+4]
        require(new["target"] == explicit["target"] != old["target"] and
                new["version"] == "API_2" and old["version"] == "API_1" and
                miss["event"] == "missing", (new, old, explicit, miss))
    require(trace[-2]["owner"] == "red.so", trace[-2])

    # A surviving child keeps its original loader while that mapping
    # lives. Reopening an ancestor by name cannot restore a broken edge.
    for root, later, remaining in [
            ("hub", ["pair", "red"], []), ("hub", ["pair"], []),
            ("wrap", ["pair"], ["blue"]), ("wrap", ["pair", "red"], ["blue"]),
            ("wrap", ["red", "pair"], ["blue"]), ("wrap", ["red"], []),
            ("mix", ["pair"], []), ("hood", ["hub", "pair"], ["blue", "variants"])]:
        ask = query(NEXT, "red", 1)
        ops = [load(root), *map(load, later), ask, close(root, 1), ask, load(root), ask]
        trace = compare(files, ops, [], [])
        require(trace[-5]["owner"] == "blue.so", trace[-5])
        for snap in trace[-3::2]:
            red, = [f for f in snap["frames"] if f["name"] == "red.so"]
            require(red["origin"] == root+".so" and red["generation"] == 1, red)
            require(snap["search"] == [name+".so" for name in remaining], snap)

    # A replacement list is just wrap and its direct child pair.
    # A handle acquired before the close preserves the full subtree.
    # Promotion must publish the actual list in either case.
    for early in (False, True):
        ops = [load("wings"), load("across")]
        if early:
            ops.append(load("wrap"))
        ops += [close("wings", 1), query(DEFAULT, "wrap", 1), query(NEXT, "wrap", 1),
                load("wrap", "no-load", "global"), query("handle", "wrap", 1),
                query(DEFAULT, "wrap", 1), load("caller"), query(DEFAULT, "caller", 4+int(early))]
        trace = compare(files, ops, [], [])
        expected = ["wrap.so", "pair.so"] + (["red.so", "blue.so"] if early else [])
        require(trace[-7]["owner"] == "blue.so" and trace[-6]["search"] == expected[1:], trace[-7:-5])
        require(trace[-4]["search"] == trace[-4]["globals"] == expected, trace[-4])
        require(trace[-3]["owner"] == ("red.so" if early else "blue.so"), trace[-3])
        require(trace[-1]["owner"] == ("red.so" if early else None), trace[-1])

    # DEFAULT adds a relocation dependency. Ordinary handle lookup
    # does not retain the library after the last direct close.
    ops = [load("caller"), load("red", "global"), query(DEFAULT, "caller", 1),
           close("red", 2), query(DEFAULT, "caller", 1), close("caller", 1)]
    trace = compare(files, ops, [], [])
    require(trace[3]["frames"][0]["lookups"] == ["red.so"] and not trace[-1]["frames"], trace)
    compare(files, [load("red"), query("handle", "red", 1), close("red", 1)], [], [])

    for policy, owner in [([], "weak.so"), (["dynamic-weak"], "blue.so")]:
        ops = [load("weak", "global"), load("blue", "global"), query(DEFAULT, "blue", 2)]
        trace = compare(files, ops, policy, [])
        require(trace[-1]["owner"] == owner, trace)

    # Only full symbolic binding changes RTLD_DEFAULT. The direct handle
    # still starts at its own root, and NEXT starts after the caller.
    for tag, owner in [("bound", "bound.so"), ("partial", "blue.so")]:
        ops = [load("blue", "global"), load(tag), query(DEFAULT, tag, 2),
               query(DEFAULT, tag, 2, "ns4_word"), query(DEFAULT, tag, 2, API[0], "LOCAL"),
               query("handle", tag, 2), query(NEXT, tag, 2), close("blue", 1), close(tag, 2)]
        trace = compare(files, ops, [], [])
        require([x["owner"] for x in trace[2:7]] == [owner, owner, owner, tag+".so", "red.so"], trace)
        require(trace[2]["search"][0] == owner and len(trace[2]["search"]) == 3, trace[2])
        retained = {frame["name"] for frame in trace[-2]["frames"]}
        require(("blue.so" in retained) == (owner == "blue.so") and not trace[-1]["frames"], trace)

    for policy, owner in [([], "boundweak.so"), (["dynamic-weak"], "blue.so")]:
        ops = [load("blue", "global"), load("boundweak"), query(DEFAULT, "boundweak", 2)]
        trace = compare(files, ops, policy, [])
        require(trace[-1]["owner"] == owner, trace)

    ops = [load("first"), load("second"), query("handle", "second", 2, "uniq"),
           query("handle", "first", 1, "uniq"), close("first", 1), close("second", 2)]
    trace = compare(files, ops, [], [])
    require(not trace[1]["unique"] and trace[2]["target"] == trace[3]["target"] and
            trace[-1]["permanent"] == ["second.so"], trace)

    simulate(files, [load("hub"), query("handle", "red", 1)], failure="direct handle")
    simulate(files, [load("red"), close("red", 1), load("red"), query(DEFAULT, "red", 1)],
             failure="stale mapping generation")
    simulate(files, [load("red"), query("handle", "red", 1, "")], failure="invalid lookup name")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    for tool in (args.reference.resolve(), "ld.bfd", "ld.lld", args.bald.resolve()):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            exercise(images(tool, args.reference.resolve()))
    print("Matched handle, RTLD_DEFAULT and RTLD_NEXT addresses, dlvsym versions and provider lifetime")


if __name__ == "__main__":
    main()
