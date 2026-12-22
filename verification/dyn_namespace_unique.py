"""Unique data across independent RTLD_LOCAL groups and generation changes."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from dyn_namespace import close, compare, inspect, load, simulate
from link_dynamic_unique import unique
from link_reference_tools import assemble, require, run


def exercise(tool):
    files = {}
    for label, value, binding, used in [
            ("first", 11, "gnu_unique_object", True), ("second", 27, "gnu_unique_object", True),
            ("idle", 39, "gnu_unique_object", False), ("plain", 45, "object", False),
            ("other", 87, "object", True)]:
        name = label+".so"
        obj = unique(label, value, binding=binding, reference=used)
        run(tool, "-o", name, "-shared", "-soname", name, obj)
        files[name] = inspect(name)
    for x, y in [("first", "second"), ("second", "first")]:
        for flags in [(), ("now",), ("global",)]:
            ops = [load(x, *flags), load(y), close(x, 1), close(y, 2), load(y, "no-load"),
                   load(x, "no-load"), close(x, 1), load(y), close(y, 4)]
            trace = compare(files, ops, [], [])
            for record in trace:
                entry, = record["unique"]
                require(entry["owner"] == x+".so" and entry["name"] == "uniq" and
                        record["permanent"] == [entry["owner"]], record)
                for frame in record["frames"]:
                    require(frame["slots"][0]["word"] == entry["address"], record)
            require(trace[4]["event"] == "failed" and trace[5]["event"] == "opened", trace)
    for label in ["idle", "plain", "other"]:
        ops = [load(label), close(label, 1), load(label, "no-load")]
        trace = compare(files, ops, [], [])
        require(all(not r["unique"] and not r["permanent"] for r in trace), trace)
    # The ordinary visible winner prevents selection of a unique definition.
    ops = [load("plain", "global"), load("first"), close("plain", 1), close("first", 2)]
    trace = compare(files, ops, [], [])
    require(not trace[-1]["frames"] and all(not r["unique"] for r in trace), trace)
    # A successful reference can pin an earlier provider that had no
    # initial references of its own. Other local objects remain independent.
    ops = [load("idle", "global"), load("first"), close("idle", 1), close("first", 2)]
    trace = compare(files, ops, [], [])
    require(not trace[0]["unique"] and trace[-1]["permanent"] == ["idle.so"], trace)
    ops = [load("first"), load("other"), close("other", 2), close("first", 1)]
    trace = compare(files, ops, [], [])
    require(len(trace[-1]["frames"]) == 1, trace)
    # Registering a unique name must not expose an unrelated symbol
    # from a local provider to another group.
    assemble("missing", """
.data
.globl pointer
.type pointer,@object
pointer: .quad answer
.size pointer,8
""")
    run("ld.bfd", "-shared", "-o", "missing.so", "-soname", "missing.so", "missing.o")
    files["missing.so"] = inspect("missing.so")
    before, failed = compare(files, [load("first"), load("missing")], [], [])
    require(failed["event"] == "failed" and failed["unique"] == before["unique"] and
            failed["frames"] == before["frames"], failed)
    run("ld.bfd", "-shared", "-o", "bad.so", "-soname", "bad.so", "first.o",
        assemble("bad", ".data\n.quad unavailable"))
    failed, after = simulate([*files, "bad.so"], [load("bad"), load("second")])
    require(failed["event"] == "failed" and not failed["unique"] and
            after["unique"][0]["owner"] == "second.so", (failed, after))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    for tool in [options.reference.resolve(), "ld.bfd", "ld.lld"] + (
            [options.bald.resolve()] if options.bald else []):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            exercise(tool)
    print("Checked canonical data, lazy registration, pinning, isolation and load rollback")


if __name__ == "__main__":
    main()
