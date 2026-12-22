"""Compare simultaneous dlmopen groups, lookup scopes and binding words."""

import argparse
from contextlib import chdir
import json
from pathlib import Path
import sys
import tempfile

from dyn_namespace import BIASES, call, close, load, simulate
from dyn_namespace_lookup import DEFAULT, NEXT, images, query
from link_reference_tools import require, run


NATIVE = Path(__file__).resolve().with_name("dyn_namespace_world_native.py")


def create(tag, *flags):
    return ["new", tag+".so", *flags]


def within(ns, operation):
    return ["in", str(ns), *operation]


def compare(files, ops, answers=()):
    path = Path("multi.json")
    path.write_text(json.dumps(dict(images=files, operations=ops)))
    actual = [json.loads(s) for s in run(sys.executable, NATIVE, path).splitlines()]
    trace = simulate(files, ops)
    require(len(trace) == len(ops) == len(actual), ops)
    calls = []
    previous = {}
    for i, (snap, native) in enumerate(zip(trace, actual)):
        ns = snap["namespace"]
        ctx = (i, ops[i])
        require(snap["event"] == native["event"], (ctx, snap, native))
        if native["event"] != "failed":
            require(ns == native["ns"], (ctx, ns, native))
        spaces = {s["namespace"]: s for s in snap["spaces"]}
        require(set(spaces) == set(map(int, native["spaces"])), (ctx, spaces, native))
        native_bases = set()
        for number, space in spaces.items():
            if number != ns or native["event"] == "failed":
                require(space == previous[number], (ctx, space, previous))
            observed = native["spaces"][str(number)]
            bases = observed["bases"]
            require(native_bases.isdisjoint(bases.values()), (ctx, native))
            native_bases.update(bases.values())
            frames = {f["name"]: f for f in space["frames"]}
            require(set(bases) == set(frames), (ctx, bases, frames))

            def absolute(addr):
                if not addr:
                    return 0
                owner, = [k for k, f in frames.items() if f["base"] == addr-addr%BIASES]
                return bases[owner]+addr%BIASES

            for name, frame in frames.items():
                words = {str(s["site"]): absolute(s["word"]) for s in frame["slots"]}
                require(words == observed["words"][name], (ctx, space, observed))
            if number == ns and native["event"] in ("found", "missing"):
                require(absolute(snap["target"]) == native["result"], (ctx, snap, native))
                if snap["event"] == "found":
                    require(bases[snap["owner"]]+snap["target"]%BIASES == native["result"],
                            (ctx, snap, native))
            if number == ns and native["event"] == "called":
                # These histories use normal caching. Compare the returned
                # target with the native caller's actual JUMP_SLOT as well
                # as the result code and complete relocation snapshots.
                caller, _, site = ops[i][-3:]
                require(absolute(snap["target"]) == observed["words"][caller][site],
                        (ctx, snap, native))
        if snap["event"] == "called":
            calls.append(native["result"])
        previous = spaces
    require(calls == list(answers), (calls, answers))
    return trace


def secondary(files):
    def first(op):
        return within(1, op)

    # The first group can interpose without an RTLD_GLOBAL promotion.
    # This does not change a direct handle's order or the loader chain.
    for tag, owner in [("red", "blue.so"), ("partial", "blue.so"), ("bound", "bound.so")]:
        ops = [create("blue"), first(load(tag)), first(query(DEFAULT, tag, 2)),
               first(query("handle", tag, 2)), first(query(NEXT, tag, 2))]
        trace = compare(files, ops)
        require([s["owner"] for s in trace[2:]] ==
                [owner, tag+".so", None if tag == "red" else "red.so"], trace)
        require(not trace[-1]["spaces"][0]["globals"], trace[-1])

    # Losing an unrelated first group inserts a dependency's immediate
    # list before its surviving original group. The grandchild red must
    # not jump ahead of blue in that group's breadth-first search.
    ops = [create("variants"), first(load("wings")), first(close("variants", 1)),
           first(query(DEFAULT, "wrap", 2)), first(query(DEFAULT, "wrap", 2, "ns4_beta", "LOCAL")),
           first(query(NEXT, "wrap", 2)), first(load("wrap")), first(query("handle", "wrap", 2))]
    trace = compare(files, ops)
    require([trace[i]["owner"] for i in (3, 4, 5, 7)] == ["blue.so"]*3+[None], trace)
    require(trace[3]["search"] == ["wrap.so", "pair.so", "wings.so", "blue.so", "red.so"], trace[3])

    # The first group's search list includes transitive dependencies.
    # Resolving a definition can retain just the supplying dependency.
    ops = [create("hub"), first(load("caller")), first(query(DEFAULT, "caller", 2)),
           first(close("hub", 1)), first(query(DEFAULT, "caller", 2)),
           first(load("weak")), first(query(DEFAULT, "weak", 3))]
    trace = compare(files, ops)
    require([trace[i]["owner"] for i in (2, 4, 6)] == ["red.so", None, "red.so"], trace)

    # After the first mapping unloads, a caller that already exists
    # loses that list. Only a new arrival sees the next first group.
    ops = [create("red"), first(load("blue")), first(load("caller")), first(close("red", 1)),
           first(query(DEFAULT, "caller", 3)), first(load("red")), first(query(DEFAULT, "caller", 3)),
           first(query(DEFAULT, "red", 4))]
    trace = compare(files, ops)
    require([trace[i]["search"] for i in (4, 6, 7)] ==
            [["caller.so"], ["caller.so"], ["blue.so", "red.so"]], trace)

    # A pending lazy slot loses visibility of an unpinned interposer.
    # An eager or previously called slot keeps its original binding.
    for flags, early, results in [([], False, [42]), (["now"], False, [52]), ([], True, [51, 52])]:
        ops = [create("weak"), first(load("hub", *flags))]
        if early:
            ops.append(first(call(files, "hub", 2, 0)))
        ops += [first(close("weak", 1)), first(call(files, "hub", 2, 1)), first(close("hub", 2))]
        trace = compare(files, ops, results)
        frames = trace[1]["spaces"][0]["frames"]
        hub, = [f for f in frames if f["name"] == "hub.so"]
        require(hub["initial"] == ["weak.so", "hub.so", "red.so", "blue.so", "variants.so"], hub)
        require(not trace[-1]["spaces"], trace[-1])


def exercise(files):
    secondary(files)

    def first(op):
        return within(1, op)

    def second(op):
        return within(2, op)

    ops = [load("blue", "global"), load("hub"), create("hub"), create("hub", "now"),
           query(DEFAULT, "hub", 2), first(query(DEFAULT, "hub", 1)), second(query(NEXT, "red", 1)),
           call(files, "hub", 2, 0), first(call(files, "hub", 1, 0)), second(call(files, "hub", 1, 0)),
           first(query("handle", "hub", 1, "ns4_op", "API_1")),
           second(query("handle", "hub", 1, "ns4_op", "API_2")),
           first(load("blue", "no-load")), first(close("blue", 1)), first(close("hub", 1)),
           create("hub"), first(call(files, "hub", 3, 1)), second(call(files, "hub", 1, 1)),
           close("hub", 2), close("blue", 1), second(close("hub", 1)), first(close("hub", 3))]
    trace = compare(files, ops, [71, 41, 41, 42, 42])
    require([s["owner"] for s in trace[4:7]] == ["blue.so", "red.so", "blue.so"], trace[4:7])
    require(trace[15]["namespace"] == 1 and not trace[-1]["spaces"], trace[-1])
    simulate(files, ops[:16]+[first(query("handle", "hub", 1))], failure="stale mapping generation")

    # Each namespace must establish its own canonical data address.
    ops = [load("caller"), create("caller"), create("caller")]
    for i, (a, b) in enumerate((("first", "second"), ("second", "first"), ("first", "second"))):
        ops += [within(i, op) for op in [load(a), load(b), query("handle", a, 2, "uniq"),
                query("handle", b, 3, "uniq"), close(a, 2), close(b, 3)]]
    trace = compare(files, ops)
    spaces = trace[-1]["spaces"]
    require([s["unique"][0]["owner"] for s in spaces] == ["first.so", "second.so", "first.so"], spaces)
    require(len({s["unique"][0]["address"] for s in spaces}) == 3, spaces)

    ops = [load("blue", "global"), create("red", "global"), create("caller"),
           first(query(DEFAULT, "caller", 1)), first(load("blue", "no-load")),
           first(load("red", "global")), first(load("red")), first(query("handle", "red", 2)),
           first(close("red", 2)), first(close("caller", 1)), first(load("blue")), close("blue", 1)]
    trace = compare(files, ops)
    require([i for i, s in enumerate(trace) if s["event"] == "failed"] == [1, 4, 5, 10], trace)

    ops = [create("caller"), create("caller"), first(load("red", "no-delete")),
           first(close("red", 2)), second(load("red", "no-load")),
           first(load("red", "no-load")), first(query("handle", "red", 2))]
    trace = compare(files, ops)
    require(trace[4]["event"] == "failed" and trace[-1]["owner"] == "red.so", trace[-1])

    # A pin retains the namespace even after its last direct handle
    # closes. Call a pending slot, reopen the pinned mapping and reuse
    # the other namespace number without disturbing the cached word.
    ops = [create("hub", "no-delete"), first(close("hub", 1)), create("hub"),
           first(call(files, "hub", 1, 0)), second(close("hub", 1)),
           first(load("hub", "no-load")), first(close("hub", 1)), create("hub"),
           first(call(files, "hub", 1, 0)), second(close("hub", 2))]
    trace = compare(files, ops, [41, 41])
    require([trace[i]["namespace"] for i in (2, 7)] == [2, 2], trace)
    require(trace[3]["target"] == trace[8]["target"] and trace[3]["pending"] and
            not trace[8]["pending"], trace)
    retained, = trace[-1]["spaces"]
    require(retained["namespace"] == 1 and not retained["handles"], retained)

    # An unused unique definition lets the slot retire. Looking it up
    # first pins its owner and prevents reuse of that namespace.
    ops = [create("first"), first(close("first", 1)), create("first"),
           first(query("handle", "first", 2, "uniq")), first(close("first", 2)),
           create("first"), first(load("first", "no-load")),
           first(query("handle", "first", 2, "uniq")), second(close("first", 1))]
    trace = compare(files, ops)
    require(not trace[1]["spaces"] and trace[2]["namespace"] == 1 and
            trace[5]["namespace"] == 2 and trace[3]["target"] == trace[7]["target"], trace)

    trace = compare(files, [create("caller")]*16)
    require([s["namespace"] for s in trace] == [*range(1, 16), None] and
            trace[-1]["event"] == "failed" and trace[-1]["spaces"] == trace[-2]["spaces"], trace[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    for tool in (args.reference.resolve(), "ld.bfd", "ld.lld", args.bald.resolve()):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            exercise(images(tool, args.reference.resolve()))
    print("Matched separate dlmopen mappings, addresses, words, cache states, retirement and ID reuse")


if __name__ == "__main__":
    main()
