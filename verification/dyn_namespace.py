"""Compare changing RTLD_GLOBAL and local lookup scopes with glibc, one prefix at a time."""

import argparse
from contextlib import chdir
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from lean_replay import lean_command
from link_dynamic_code import build
from link_reference_tools import assemble, require, run


NATIVE = Path(__file__).resolve().with_name("dyn_namespace_native.py")
BIASES = 1 << 32
CODES = {"fallback": 10, "red": 40, "blue": 70, "weak": 50, "other": 60, "first": 20, "second": 30}
API = ["ns4_alpha", "ns4_beta"]


def functions(code, weak):
    source = ""
    for i, name in enumerate(API):
        source += f"""
.text
{'.weak' if weak else '.globl'} {name}
.type {name},@function
{name}: mov ${code+i+1},%eax; ret
.size {name},.-{name}
"""
    return source


def data(name, value):
    return f"""
.data
.globl {name}
.type {name},@object
{name}: .quad {value}
.size {name},.-{name}
"""


CALLS = "".join(f"""
.text
.globl call{i}
.type call{i},@function
call{i}: jmp {name}@PLT
.size call{i},.-call{i}
""" for i, name in enumerate(API))


def inspect(path):
    syms = {}
    for line in run("readelf", "-WsD", path).splitlines():
        cols = line.split()
        if len(cols) >= 8 and cols[3] == "FUNC" and cols[6] != "UND":
            syms[cols[7].split("@")[0]] = int(cols[1], 16)
    sites, calls, jumps = [], {}, {}
    for line in run("readelf", "-Wr", path).splitlines():
        cols = line.split()
        if len(cols) < 3 or not cols[2].startswith("R_X86_64_"):
            continue
        site = str(int(cols[0], 16))
        sites.append(site)
        if cols[2] == "R_X86_64_JUMP_SLOT":
            i = API.index(cols[4].split("@")[0])
            calls[site] = syms["call"+str(i)]
            jumps[i] = site
    return dict(syms=syms, sites=sites, jumps=jumps, calls=calls)


def images(ref, tool):
    files = {}

    def library(name, source, deps=(), version=None, now=False, runtime=()):
        path = name+".so"
        args = ["--hash-style=both", "-z", "relro", "-z", "now" if now else "lazy", "-rpath",
                "$ORIGIN", "--no-as-needed", "-shared", "-soname", path]
        if version:
            script = path+".map"
            Path(script).write_text(version+" { global: ns4_alpha; ns4_beta; ns4_cell; };")
            args += ["--version-script="+script]
        args += [assemble(name, source), *(x+".so" for x in deps)]
        if tool == ref and runtime:
            args += ["--runtime", *(x+".so" for x in runtime)]
        build(tool, ref, path, args)
        files[path] = inspect(path)

    for name in ["red", "blue", "weak", "other", "fallback"]:
        source = functions(CODES[name], name == "weak")+data("ns4_cell", CODES[name])
        library(name, source, version="V2" if name == "other" else "V1")
    library("client", CALLS+data("ns4_pointer", "ns4_cell"), ["fallback"])
    library("eager", CALLS, ["fallback"], now=True)
    library("loose", CALLS)
    library("pointer", data("ns4_pointer", "ns4_cell"))
    library("weakptr", ".weak ns4_cell\n"+data("ns4_pointer", "ns4_cell"))
    library("shared", CALLS, ["fallback"])
    library("carrier", data("sentinel", "1"), ["red"])
    for name in ["first", "second"]:
        library(name, functions(CODES[name], False)+data("ns4_cell", CODES[name]),
                ["shared"], "V1", runtime=["fallback"])
    return files


def simulate(files, ops, policy=(), failure=None):
    manifest = dict(images=list(files), policy=list(policy), operations=ops)
    path = Path("namespace.json")
    path.write_text(json.dumps(manifest))
    output = run(*lean_command("DynNamespaceReplay"), path, failure=failure)
    return None if failure else json.loads(output)


def native(files, ops, policy, fault):
    manifest = Path("observe.json")
    manifest.write_text(json.dumps(dict(images=files, operations=ops)))
    env = {"LD_"+flag.upper().replace("-", "_"): "1" for flag in policy if flag != "strict"}
    proc = subprocess.run([sys.executable, NATIVE, manifest], env=env, text=True, capture_output=True,
                          timeout=30)
    if fault:
        require(proc.returncode == 127 and "undefined symbol: ns4_alpha" in proc.stderr, proc)
    else:
        require((proc.returncode, proc.stderr) == (0, ""), proc)
    return [json.loads(line) for line in proc.stdout.splitlines()]


def compare(files, ops, policy, answers, fault=False):
    trace = simulate(files, ops, policy)
    observed = native(files, ops, policy, fault)
    require(len(trace) == len(ops) == len(observed)+int(fault), (ops, trace, observed))
    if fault:
        require(trace[-1]["event"] == "called" and trace[-1]["target"] is None, trace[-1])
    results = []
    for i, (lean, actual) in enumerate(zip(trace, observed)):
        ctx = ops[:i+1], policy
        bases = actual["bases"]
        frames = {frame["name"]: frame for frame in lean["frames"]}
        require(lean["event"] == actual["event"] and set(frames) == set(bases), (ctx, lean, actual))

        def identify(addr):
            name = list(files)[addr//BIASES-1]
            require(name in frames and frames[name]["base"] == addr-addr%BIASES, (ctx, addr, frames))
            return name, addr%BIASES

        for name, frame in frames.items():
            words = actual["words"][name]
            require(len(frame["slots"]) == len(words), (ctx, words, frame))
            for slot in frame["slots"]:
                value = slot["word"]
                if value:
                    owner, offset = identify(value)
                    value = bases[owner]+offset
                require(words[str(slot["site"])] == value, (ctx, frame, words, bases))
        if lean["event"] == "found":
            owner, offset = identify(lean["target"])
            require(lean["owner"] == owner and actual["result"] == bases[owner]+offset,
                    (ctx, lean, actual))
        if lean["event"] == "missing":
            require(lean["target"] is None and actual["result"] == 0, (ctx, lean, actual))
        if lean["event"] == "called":
            owner, offset = identify(lean["target"])
            symbol, = [k for k, v in files[owner]["syms"].items() if v == offset]
            result = CODES[owner[:-3]]+API.index(symbol)+1
            require(actual["result"] == result, (ctx, owner, result, actual))
            results.append(result)
    require(results == answers, (ops, results, answers))
    return trace


def load(name, *flags):
    return ["load", name+".so", *flags]


def close(name, gen):
    return ["close", name+".so", str(gen)]


def call(files, name, gen, index):
    key = name+".so"
    return ["call", key, str(gen), files[key]["jumps"][index]]


def histories(files):
    def a(gen=1, name="client"):
        return call(files, name, gen, 0)

    def b(gen=1, name="client"):
        return call(files, name, gen, 1)

    red = load("red", "global")
    blue = load("blue", "global")
    # An already cached call and an eager pointer keep their values. A
    # different slot sees red. Closing red cannot release it before client.
    late = [load("client"), a(), red, a(), b(), close("red", 2), blue, b(),
            close("client", 1), load("client"), a(4), b(4), close("blue", 3), close("client", 4)]
    yield "late", late, [], [11, 11, 42, 42, 71, 72]
    yield "uncached", late, ["bind-not"], [11, 41, 42, 42, 71, 72]
    yield "immediate", late, ["bind-now"], [11, 11, 12, 12, 71, 72]
    yield "local", [load("red"), load("client"), a(2), close("red", 1), load("blue"),
                    load("blue", "no-load", "global"), close("blue", 3), red, b(2),
                    close("blue", 3), b(2), close("red", 5), close("client", 2)], [], [11, 72, 72]
    yield "promote", [load("loose", "now"), load("loose"), load("carrier"),
                      load("carrier", "global", "no-load"), a(1, "loose"),
                      close("carrier", 2), close("carrier", 2), b(1, "loose"),
                      close("loose", 1), load("red", "no-load")], [], [41, 42]
    yield "pin", [load("pointer"), red, load("pointer"), close("red", 1),
                  load("red", "no-load"), close("red", 1), close("pointer", 2),
                  load("red", "no-load")], [], []
    yield "lazy-then-now", [load("loose"), load("loose", "now"), red, a(1, "loose"),
                           close("loose", 1), close("loose", 1), close("red", 3)], [], [41]
    yield "nodelete", [load("client", "no-delete"), a(), close("client", 1), red,
                       load("client", "no-load"), a(), b(), close("client", 1), close("red", 2)], [], [11, 11, 42]
    yield "file-now", [load("eager"), blue, a(1, "eager"), b(1, "eager"),
                       close("blue", 2), close("eager", 1)], [], [11, 12]
    yield "version", [load("other", "global"), load("client"), a(2), red, b(2),
                      close("client", 2), close("other", 1), close("red", 3)], ["strict"], [11, 42]
    weak = [load("weak", "global"), red, load("client"), a(3), b(3), close("red", 2),
            close("weak", 1), close("client", 3)]
    yield "weak", weak, [], [51, 52]
    yield "dynamic-weak", weak, ["dynamic-weak"], [41, 42]
    yield "startup", [["startup", "red.so"], blue, load("client"), a(3), b(3),
                      close("client", 3), close("blue", 2)], [], [41, 42]
    # A shared dependency's local groups change while it stays resident.
    yield "shared", [load("first"), load("second"), close("first", 1), a(1, "shared"),
                     b(1, "shared"), close("second", 2)], [], [11, 12]
    yield "cycle", [load("first"), load("second"), a(1, "shared"), close("first", 1),
                    b(1, "shared"), close("second", 2)], [], [21, 22]
    yield "weak-zero", [load("weakptr"), red, close("red", 2), close("weakptr", 1)], [], []
    yield "release", [load("client"), red, close("red", 2), b(), close("client", 1)], [], [12]
    yield "preempt", [load("weak", "global"), load("loose"), a(2, "loose"), red, a(2, "loose"), b(2, "loose"),
                      close("weak", 1), close("red", 3), close("loose", 2)], ["dynamic-weak"], [51, 51, 42]
    yield "uncached-pin", [load("loose"), red, a(1, "loose"), close("red", 2),
                           a(1, "loose"), close("loose", 1)], ["bind-not"], [41, 41]
    yield "required", [load("loose", "now"), load("red"), load("loose", "now"),
                       load("red", "no-load", "global"), load("loose", "now"),
                       close("red", 1), close("red", 1), a(3, "loose"), close("loose", 3)], [], [41]


def controls(ref, tool, files):
    load_client = load("client")
    call_client = call(files, "client", 1, 0)
    trace = [load_client, close("client", 1), load_client]
    simulate(files, [*trace, call_client], failure="stale mapping generation")
    simulate(files, [*trace, close("client", 1)], failure="stale mapping generation")
    simulate(files, [load_client, close("fallback", 1)], failure="no direct handle")
    simulate(files, [load_client, ["call", "client.so", "1", "0"]], failure="unknown PLT slot")
    simulate(files, [load_client, ["startup", "red.so"]], failure="already started")
    simulate(files, [load("red", "global", "global")], failure="invalid flags")
    simulate([*files, "client.so"], [load_client], failure="ambiguous SONAME")
    simulate(files, [close("red", 1)], failure="object is not resident")
    compare(files, [load("red"), load("loose"), call(files, "loose", 2, 0)], [], [], fault=True)
    # The version requirement on the dependency has to be checked even
    # when an earlier global object provides that exact symbol version.
    provider = Path("fallback.so")
    provider.rename("saved")
    try:
        absent = {n: im for n, im in files.items() if n != "fallback.so"}
        script = [load("red", "global"), load_client, close("red", 1)]
        require(compare(absent, script, [], [])[1]["event"] == "failed", "missing library")
        build(tool, ref, provider, ["-shared", "-soname", str(provider),
                                    "--version-script=other.so.map", "fallback.o"])
        result = compare(files, script, [], [])
        require(result[1]["reason"] == "missing provider version", result)
    finally:
        Path("saved").replace(provider)


def matrix(ref, tool):
    files = images(ref, tool)
    count = 0
    slots = 0
    for label, ops, policy, answers in histories(files):
        trace = compare(files, ops, policy, answers)
        if label == "late":
            require(trace[5]["globals"] == ["red.so"] and trace[8]["globals"] == ["blue.so"], trace)
        if label == "promote":
            require(trace[3]["globals"] == ["carrier.so", "red.so"] and
                    trace[6]["globals"] == ["red.so"] and not trace[-1]["frames"], trace)
        if label == "cycle":
            require(not trace[-1]["frames"], trace)
        if label == "required":
            require([snapshot["event"] for snapshot in trace[:3]] == ["failed", "opened", "failed"], trace)
        count += len(trace)
        slots += sum(len(f["slots"]) for s in trace for f in s["frames"])
    controls(ref, tool, files)
    print(f"{tool} matched glibc across {count} operation prefixes and {slots} relocation words")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [ref, "ld.bfd", "ld.lld"]
    if args.bald:
        tools.append(args.bald.resolve())
    for tool in tools:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            matrix(ref, tool)


if __name__ == "__main__":
    main()
