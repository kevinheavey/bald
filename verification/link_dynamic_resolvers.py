"""Compare the checked resolver history with glibc's installed words."""

import ctypes as ct
import json
import os
from pathlib import Path
import sys

from dyn_ifunc import bias
from link_dynamic import sections
from link_dynamic_code import build
from link_dynamic_objects import link
from link_reference_tools import assemble, rela_entries, require, run, symbol_name


PROVIDER = """
.data
.balign 8
.globl counter
.type counter,@object
counter:
.Lcount: .quad 0
.size counter,8
.text
.globl odd, even
.type odd,@function
.type even,@function
odd:
.Lodd: mov $41,%eax
       ret
.size odd,.-odd
even:
.Leven: mov $42,%eax
        ret
.size even,.-even
.globl alpha, beta
.type alpha,@gnu_indirect_function
.type beta,@gnu_indirect_function
alpha:
beta:
    mov .Lcount(%rip),%rax
    add $1,%rax
    mov %rax,.Lcount(%rip)
    test $1,%al
    lea .Lodd(%rip),%rax
    lea .Leven(%rip),%rdx
    cmove %rdx,%rax
    ret
.size alpha,.-alpha
.size beta,.-beta
"""
CALLER = """
.data
.balign 8
.globl pointer
pointer: .quad alpha+7
.text
.globl use_alpha, use_beta
.type use_alpha,@function
.type use_beta,@function
use_alpha: jmp alpha@PLT
.size use_alpha,.-use_alpha
use_beta: jmp beta@PLT
.size use_beta,.-use_beta
"""


def trace(ref, args, *libraries, sites=(), fuel=32, cache=True, host=None, libc=False, failure=None):
    """Run the resolvers of the Lean linker's own link of `args`, whose libraries are these files. The rows
    have the kind, site, resolver and result of each run, and the word at the site in the end."""
    flags = [*(f"--with={p}" for p in libraries), *(f"--call={p}" for p in sites)]
    if not cache:
        flags.append("--uncached")
    if libc:
        flags.append("--libc")
    if host:
        flags.append(f"--host={host}")
    text = run(Path(ref).with_name("SystemLinkRunMain"), "resolves", str(fuel), *flags, *args, failure=failure)
    if failure:
        require(not text, "unexpected partial history")
        return []
    return [("uncached" if kind == "lazy" and not cache else kind, *map(int, row))
            for kind, *row in (line.split() for line in text.splitlines())]


def slots(path):
    data = path.read_bytes()
    sec = sections(data)
    return {(kind, symbol_name(data, sec, i, True).decode()): site
            for name in (".rela.dyn", ".rela.plt") if name in sec
            for _, site, kind, i, _ in rela_entries(data, sec, name)}


def observe(directory, sequence):
    # A fresh namespace for every schedule. Only the real glibc loader
    # writes slots in this process. Normalize each pointer by its owner.
    provider = ct.CDLL(str(directory/"resolver.so"), mode=os.RTLD_NOW)
    path = directory/"calls.so"
    client = ct.CDLL(str(path), mode=os.RTLD_LAZY)
    table = slots(path)
    count = ct.c_uint64.in_dll(provider, "counter")
    actual = [getattr(client, "use_"+name)() for name in sequence]
    caller, owner = bias(client), bias(provider)
    # With LD_BIND_NOT the delayed words keep pointing into the caller.
    # Keep the raw addresses for independent comparison on the test side.
    words = {str(p): ct.c_uint64.from_address(caller+p).value for p in table.values()}
    print(json.dumps([count.value, actual, caller, owner, words]))


def resolver_rows(ref, tools):
    obj = assemble("resolution", PROVIDER)
    caller = assemble("delayed", CALLER)
    Path("dispatch.map").write_text("VER_1 { global: alpha; beta; counter; odd; even; };")
    for name, tool in tools:
        directory = Path("resolver-"+name)
        directory.mkdir()
        provider = directory/"resolver.so"
        build(tool, ref, provider, ["-shared", "-soname", provider.name, "--version-script=dispatch.map", obj])
        raw = provider.read_bytes()
        sec = sections(raw)
        off, size = sec[".dynsym"]
        syms = {symbol_name(raw, sec, i, True).decode():
                int.from_bytes(raw[off+i*24+8:off+i*24+16], "little") for i in range(size//24)}
        origin = 1 << 32
        resolver = origin+syms["alpha"]
        require(resolver == origin+syms["beta"], "resolver aliases lost")
        path = directory/"calls.so"
        for mode in ("now", "lazy"):
            args = ["-shared", "-soname", path.name, "-rpath", "$ORIGIN", "-z", mode, caller, provider]
            link(ref, path, args)
            table = slots(path)
            pointer = table[1, "alpha"]
            for order in (["beta", "alpha", "alpha", "beta"], ["alpha", "beta", "alpha"]):
                requests = [table[7, x] for x in order] if mode == "lazy" else []
                for cache in (True, False):
                    rows = trace(ref, args, provider, sites=requests, cache=cache)
                    policy = [] if cache else ["LD_BIND_NOT=1"]
                    observed = run("env", "-u", "LD_BIND_NOW", "-u", "LD_BIND_NOT", *policy,
                                   sys.executable, __file__, directory.resolve(), *order)
                    count, actual, client, owner, words = json.loads(observed)
                    expected_count = 1+len(order) if requests and not cache else len(table)
                    require(count == expected_count and len(rows) == (1+len(order) if requests else count),
                            (rows, count))
                    seen = set()
                    for kind, site, pc, v, published in rows:
                        if site == pointer or not requests:
                            expected = "eager"
                        elif not cache:
                            expected = "uncached"
                        else:
                            expected = "cached" if site in seen else "lazy"
                        require((kind, pc) == (expected, resolver), rows)
                        require(v in (origin+syms["even"], origin+syms["odd"]), rows)
                        if expected == "uncached":
                            require(published == words[str(site)]-client, (rows, words))
                        else:
                            require(published == words[str(site)]-owner+origin, (rows, words))
                            require(v+(7 if site == pointer else 0) == published, rows)
                        seen.add(site)
                    require(seen == set(table.values()), rows)
                    if requests:
                        require([r[1] for r in rows[1:]] == requests, rows)
                        expected = [41 if r[3] == origin+syms["odd"] else 42 for r in rows[1:]]
                        require(actual == expected, (rows, actual))
            # Prepending one more DSO changes both the requesting sites
            # and provider addresses. Demand the same group transitively.
            outer = directory/("outer-"+mode+".so")
            obj2 = assemble("outer", ".text\n.globl outer\nouter: jmp use_alpha@PLT")
            opts = ["-shared", "-soname", outer.name, "-rpath-link", directory, obj2, path]
            link(ref, outer, opts)
            for cache in (True, False):
                expected = [(k, s+origin, a+origin, v+origin, w+origin)
                            for k, s, a, v, w in trace(ref, args, provider, cache=cache)]
                require(trace(ref, opts, path, provider, cache=cache) == expected, "transitive resolver history changed")
            trace(ref, args, provider, sites=[pointer], failure="expected a delayed IFUNC site")
            trace(ref, args, provider, fuel=1, failure="incomplete eager resolver execution")
            path.unlink()


def invalid_returns(ref):
    # Only the reference interpreter runs these instructions. The
    # structural checker alone admits bodies outside its execution model.
    base = """
.data
.balign 8
.Lptr: .quad .Lcell
.Lcell: .quad 0
.text
.globl chosen
.type chosen,@gnu_indirect_function
chosen:
    BODY
    ret
.size chosen,.-chosen
"""
    client = assemble("resolve", ".text\n.globl run\nrun: jmp chosen@PLT")
    for index, body in enumerate(("ud2", "nop", "jmp .", "lea .Lcell(%rip),%rax",
                                  "lea chosen_impl(%rip),%rax; mov %rax,.Lptr(%rip)")):
        d = Path(f"reject-{index}")
        d.mkdir()
        lib = d/"bad.so"
        data = base.replace("BODY", body)+"\nchosen_impl: ret\n"
        link(ref, lib, ["-shared", "-soname", lib.name, assemble("bad-resolver", data)])
        for mode in ("now", "lazy"):
            out = d/mode
            args = ["-z", mode, "-shared", "-soname", "check.so", client, lib]
            link(ref, out, args)
            error = "invalid eager resolver target" if index == 3 and mode == "now" else "incomplete"
            trace(ref, args, lib, failure=error)
    trace(ref, args, lib, fuel=0, failure="incomplete lazy resolver execution")
    trace(ref, args, lib, sites=["bad"], failure="expected an address")
    for cache in (True, False):
        trace(ref, args, lib, sites=[0], cache=cache, failure="expected a delayed IFUNC site")
    trace(ref, ["-shared", "-soname", lib.name, "bad-resolver.o"], failure="expected a resolver invocation")


if __name__ == "__main__":
    observe(Path(sys.argv[1]), sys.argv[2:])
