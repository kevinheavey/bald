"""Race real glibc lazy fixups against a stateful Bald-linked IFUNC."""

import argparse
import ctypes as ct
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time

from dyn_ifunc import bias
from dyn_native import LinkMap, sections


CLIENT = """
.text
.globl bald_race_call
bald_race_call: jmp bald_race_choose@PLT
"""

PAIR = CLIENT + """
.globl bald_race_call_alias
bald_race_call_alias: jmp bald_race_alias@PLT
"""

EAGER = CLIENT + """
.data
.globl bald_race_words
bald_race_words:
.quad bald_race_choose+5
.quad bald_race_choose+13
"""


# Fetch a ticket and stay inside the resolver until the observer releases
# this particular invocation. Different tickets can return different answers.
PROVIDER = """
.data
.balign 8
.globl bald_race_control
bald_race_control:
.Lcount: .quad 0
.Lgates: .zero 64
.text
.globl bald_race_choose, bald_race_alias
.type bald_race_alias,@gnu_indirect_function
bald_race_alias:
.type bald_race_choose,@gnu_indirect_function
bald_race_choose:
    mov $1,%eax
    lock xaddq %rax,.Lcount(%rip)
    lea .Lgates(%rip),%rcx
    cmp $8,%rax
    jae 2f
1:
    pause
    cmpq $0,(%rcx,%rax,8)
    je 1b
2:
    test $1,%al
    lea .Leven(%rip),%rax
    lea .Lodd(%rip),%rcx
    cmovne %rcx,%rax
    ret
.globl bald_race_even, bald_race_odd
.type bald_race_even,@function
.type bald_race_odd,@function
bald_race_even:
.Leven: mov $41,%eax
    ret
bald_race_odd:
.Lodd: mov $73,%eax
    ret
"""


def build(linker, directory):
    def emit(name, asm, *args):
        obj = directory / f"{name}.o"
        path = directory / f"{name}.so"
        subprocess.run(["as", "--64", "-o", obj], input=asm, text=True, check=True)
        subprocess.run([linker, "-shared", "-soname", path.name, "--hash-style=both",
                        "-o", path, obj, *args], check=True)
        return path

    provider = emit("bald_race_lib", PROVIDER, "-z", "now")
    emit("bald_race_eager", EAGER, "-z", "now", "--no-as-needed", provider)
    emit("bald_race_root", PAIR, "-z", "lazy", "--no-as-needed", provider)


def eager(directory):
    provider = ct.CDLL(str(directory / "bald_race_lib.so"))
    control = (ct.c_uint64 * 9).in_dll(provider, "bald_race_control")
    for i in range(1, 9):
        control[i] = 1
    path = directory / "bald_race_eager.so"
    client = ct.CDLL(str(path))
    a = bias(client)
    ptr = (ct.c_uint64 * 2).in_dll(client, "bald_race_words")
    site = sections(path)[".got.plt"][0] + 24
    slot = ct.c_uint64.from_address(a + site)
    print(a, bias(provider), ct.addressof(ptr)-a, site)
    print(control[0], *ptr, slot.value, client.bald_race_call(), control[0])


def observe(directory, order):
    if order == "eager":
        return eager(directory)
    # CDLL ORs RTLD_NOW into its mode. Use dlopen and wrap the function
    # pointer directly. CFUNCTYPE releases the GIL during the foreign call.
    lib = ct.CDLL(None)
    lib.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    lib.dlopen.restype = ct.c_void_p
    lib.dlerror.restype = ct.c_char_p
    lib.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    lib.dlsym.restype = ct.c_void_p
    lib.dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.POINTER(LinkMap))]
    client = directory / "bald_race_root.so"
    handle = lib.dlopen(os.fsencode(client), os.RTLD_LAZY)
    if not handle:
        raise RuntimeError(lib.dlerror())
    link = ct.POINTER(LinkMap)()
    if lib.dlinfo(handle, 2, ct.byref(link)) != 0:
        raise RuntimeError("dlinfo failed")
    a, b = link.contents.bias, link.contents.next.contents.bias
    site = sections(client)[".got.plt"][0] + 24
    slots = (ct.c_uint64 * 2).from_address(a + site)
    control = (ct.c_uint64 * 9).from_address(lib.dlsym(handle, b"bald_race_control"))
    call, alias = [ct.CFUNCTYPE(ct.c_int)(lib.dlsym(handle, name))
                   for name in (b"bald_race_call", b"bald_race_call_alias")]
    pair = order.startswith("pair")
    calls = [call, alias, alias] if pair else [call] * 3
    print(a, b, site, control[0], int(pair), *slots)
    results = {}

    def run(index):
        results[index] = calls[index]()

    workers = [threading.Thread(target=run, args=(i,), daemon=True) for i in range(3)]
    for i, worker in enumerate(workers):
        worker.start()
        deadline = time.monotonic() + 5
        while control[0] != i + 1:
            if time.monotonic() > deadline or not worker.is_alive():
                raise RuntimeError("missing overlapping resolver")
            time.sleep(0.001)
        print(0, i, control[0], *slots, 0)

    # Extra calls take place both while stale invocations are blocked and
    # after the final publication. Under LD_BIND_NOT each gets a fresh ticket.
    for i in range(3, 8):
        control[i+1] = 1
    for index in map(int, order.removeprefix("pair")):
        control[index+1] = 1
        workers[index].join(timeout=5)
        if workers[index].is_alive() or index not in results:
            raise RuntimeError(f"resolver {index} did not return after release")
        print(1, index, control[0], *slots, results[index])
        value = calls[index]()
        print(2, index, control[0], *slots, value)


def collect(linker, directory):
    build(linker, directory)
    env = dict(os.environ, LD_LIBRARY_PATH=str(directory))
    for key in ("LD_BIND_NOW", "LD_BIND_NOT", "LD_DYNAMIC_WEAK"):
        env.pop(key, None)

    def observe_child(order, child_env):
        return subprocess.check_output(
            [sys.executable, __file__, "--observe", directory, order],
            text=True, env=child_env, timeout=20)

    traces = []
    for cache in [0, 1]:
        child_env = env if cache else dict(env, LD_BIND_NOT="1")
        for group, perm in itertools.product(("", "pair"), itertools.permutations("012")):
            order = group + "".join(perm)
            history = observe_child(order, child_env)
            path = directory / f"trace-{cache}-{order}"
            path.write_text(f"{cache}\n" + history)
            traces.append(path)
    path = directory / "trace-eager"
    path.write_text(observe_child("eager", env))
    return [*traces, path]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        observe(Path(args.observe[0]), args.observe[1])
    else:
        with tempfile.TemporaryDirectory() as tmp:
            traces = collect(args.linker, Path(tmp))
            subprocess.run(["lean", "-DwarningAsError=true", "--run",
                            "verification/DynConcurrentReplay.lean", *traces], check=True)
            print(f"Compared {len(traces)-1} overlapping and 1 eager IFUNC histories with glibc")
