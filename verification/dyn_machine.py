"""Observe real IFUNC and init/fini machine-code effects from Bald DSOs."""
import argparse
import ctypes as ct
import itertools
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time

from dyn_ifunc import bias
from dyn_native import LinkMap, sections


PROVIDER = """
.data
.balign 8
.globl machine_data
.type machine_data,@object
machine_data:
.Lticket: .quad {initial}
.Lcalls: .quad 0
.Lvalue: .quad {value}
.Llog: .quad 0
.size machine_data,.-machine_data
.text
.globl choose,also
.type choose,@gnu_indirect_function
.type also,@gnu_indirect_function
choose:
also:
    endbr64
    mov $1,%eax
    lock xaddq %rax,.Lticket(%rip)
    testq $1,%rax
    jnz odd
    lea even_fn(%rip),%rax
    ret
odd:
    lea odd_fn(%rip),%rax
    ret
odd_fn:
    mov $9,%ecx
    jmp accumulate
even_fn:
    mov $4,%ecx
accumulate:
    mov .Lcalls(%rip),%r8
    add $1,%r8
    mov %r8,.Lcalls(%rip)
    mov .Lvalue(%rip),%rax
    add %rcx,%rax
    xor %r8,%rax
    mov %rax,.Lvalue(%rip)
    ret
"""

PROVIDER_C = """
typedef unsigned long W;
static volatile W data[4] = {7,0,21,0};
extern volatile W machine_data[4] __attribute__((alias("data")));
static W even_fn(void) {
    data[1] = data[1] + data[3];
    data[2] = (data[2] + 4) ^ data[1];
    return data[2];
}
static W odd_fn(void) {
    data[1] = data[1] + data[3];
    data[2] = (data[2] + 9) ^ data[1];
    return data[2];
}
typedef W (*target)(void);
static target pick(void) {
    W old = __atomic_fetch_add(data, 1ul, __ATOMIC_SEQ_CST);
    return (old & 1ul) ? odd_fn : even_fn;
}
extern W choose(void) __attribute__((ifunc("pick")));
extern W also(void) __attribute__((ifunc("pick")));
"""

CLIENT = """
.data
.balign 8
pointer: .quad machine_data
.section .init_array,"aw",@init_array
.balign 8
    .quad initial,second
.section .fini_array,"aw",@fini_array
.balign 8
    .quad last,first
.text
.globl invokeA,invokeB
.type invokeA,@function
.type invokeB,@function
invokeA: jmp choose@PLT
invokeB: jmp also@PLT
initial:
    mov ${loops},%ecx
    mov pointer(%rip),%rdx
1:  call hash
    sub $1,%rcx
    jne 1b
    mov $1,%ecx
    jmp record
second:
    mov $2,%ecx
    jmp record
last:
    mov $4,%ecx
    jmp record
first:
    mov $3,%ecx
record:
    mov pointer(%rip),%rdx
    mov 24(%rdx),%r9
    add %r9,%r9
    add %r9,%r9
    add %r9,%r9
    add %rcx,%r9
    mov %r9,24(%rdx)
    ret
hash:
    mov 16(%rdx),%r10
    add %r10,%r10
    add %rcx,%r10
    cmp $64,%r10
    jb 2f
    xor $67,%r10
2:  mov %r10,16(%rdx)
    ret
"""


EAGER = """
.data
.globl machine_now
.type machine_now,@object
machine_now:
.Lmachine_now:
    .quad choose+7
    .quad also
    .quad local
    .quad 0
.size machine_now,.-machine_now
.text
.type local,@gnu_indirect_function
local:
    mov $3,%eax
    lock xaddq %rax,24+.Lmachine_now(%rip)
    lea localtarget(%rip),%rax
    ret
localtarget:
    mov $9,%eax
    ret
"""

GATES = """
    cmp $3,%rax
    jae 2f
    lea .Lgates(%rip),%r11
    mov %rax,%r10
    add %r10,%r10
    add %r10,%r10
    add %r10,%r10
    add %r10,%r11
1:
    pause
    mov (%r11),%r10
    test %r10,%r10
    je 1b
2:
"""

RELEASE = """
.globl release{i}
.type release{i},@function
release{i}:
    mov $1,%eax
    mov %rax,.Lgates+{i}*8(%rip)
    ret
"""


def build(linker, directory, initial, value, loops, race=False, clang=None):
    def shared(name, source, *args, cc=None):
        obj = directory / (name + ".o")
        path = directory / (name + ".so")
        compiler = [cc, "-O2", "-fPIC", "-x", "c", "-c", "-"] if cc else ["as", "--64"]
        subprocess.run([*compiler, "-o", obj], input=source, text=True, check=True)
        subprocess.run([linker, "-shared", "-soname", path.name, "--hash-style=both",
                        "-o", path, obj, *args], check=True)
        return path

    version = directory / "exports"
    version.write_text("V1 { global: machine_data; choose; also; };\n")
    source = PROVIDER.format(initial=initial, value=value)
    if race:
        source = source.replace(".Llog: .quad 0", ".Llog: .quad 0\n.Lgates: .zero 24")
        source = source.replace("    testq", GATES + "    testq")
        source += "".join(RELEASE.format(i=i) for i in range(3))
    provider = shared("machine", PROVIDER_C if clang else source,
                      "--version-script", version, cc=clang)
    shared("client", CLIENT.format(loops=loops) + ("" if race else EAGER), "-z", "lazy", provider)


def overlap(provider, funcs, slots, words, order):
    results = {}
    workers = []

    def run(i):
        results[i] = funcs[i // 2]()

    # Each resolver has completed its locked increment and is held
    # before it can return an address to glibc.
    for i in range(3):
        th = threading.Thread(target=run, args=(i,), daemon=True)
        workers.append(th)
        th.start()
        deadline = time.monotonic() + 5
        while words[0] != i + 1:
            if time.monotonic() > deadline or not th.is_alive():
                raise RuntimeError("missing IFUNC overlap")
            time.sleep(0.001)
        print(*slots, *words)
    for i in map(int, order):
        getattr(provider, f"release{i}")()
        workers[i].join(timeout=5)
        if i not in results:
            raise RuntimeError("lost caller")
        print(results[i], *slots, *words)


def observe(directory, calls):
    # Hold the provider across dlclose to inspect destructor effects.
    provider = ct.CDLL(str(directory / "machine.so"))
    words = (ct.c_uint64 * 4).in_dll(provider, "machine_data")
    lib = ct.CDLL(None)
    lib.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    lib.dlopen.restype = ct.c_void_p
    lib.dlerror.restype = ct.c_char_p
    lib.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    lib.dlsym.restype = ct.c_void_p
    lib.dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.POINTER(LinkMap))]
    lib.dlclose.argtypes = [ct.c_void_p]
    path = directory / "client.so"
    handle = lib.dlopen(os.fsencode(path), os.RTLD_LAZY)
    if not handle:
        raise RuntimeError(lib.dlerror())
    lm = ct.POINTER(LinkMap)()
    if lib.dlinfo(handle, 2, ct.byref(lm)) != 0:
        raise RuntimeError("dlinfo failed")
    a = lm.contents.bias
    site = a + sections(path)[".got.plt"][0] + 24
    slots = (ct.c_uint64 * 2).from_address(site)
    funcs = [ct.CFUNCTYPE(ct.c_uint64)(lib.dlsym(handle, b"invoke" + c)) for c in (b"A", b"B")]
    print(a, bias(provider), ct.addressof(words), site, *slots, *words)
    if calls.startswith("r"):
        overlap(provider, funcs, slots, words, calls[1:])
        # Probe both slots after all workers finish. Workers 0 and 1
        # resolved the same slot and chose distinct implementations.
        for f in funcs:
            print(f(), *slots, *words)
    else:
        eager = lib.dlsym(handle, b"machine_now")
        irelative = a + sections(path)[".igot"][0]
        print(eager, *(ct.c_uint64 * 4).from_address(eager), irelative,
              ct.c_uint64.from_address(irelative).value)
        for c in calls:
            print(funcs[int(c)](), *slots, *words)
    if lib.dlclose(handle) != 0:
        raise RuntimeError(lib.dlerror())
    print(*words)


def collect(linker, root, clang):
    cases = []
    shapes = [(0, 5, 1), (1, 29, 6), (2**64-1, 2**63+3, 11), (7, 21, 4)]
    for i, (initial, value, loops) in enumerate(shapes):
        directory = root / str(i)
        directory.mkdir()
        build(linker, directory, initial, value, loops, clang=clang if i == 3 else None)
        for mode, env in [("lazy", {}), ("uncached", {"LD_BIND_NOT": "1"}),
                          ("now", {"LD_BIND_NOW": "1"})]:
            calls = ["01101", "10110", "01001", "10010"][i]
            live = subprocess.check_output([sys.executable, __file__, "--observe", directory, calls],
                                           env=env, text=True, timeout=10)
            cases.append(f"{i} {mode} {calls} " + " ".join(live.split()))
    race = root / "r"
    race.mkdir()
    build(linker, race, 0, 12, 3, race=True)
    for order in itertools.permutations("012"):
        calls = "r" + "".join(order)
        for mode, env in [("lazy", {}), ("uncached", {"LD_BIND_NOT": "1"})]:
            live = subprocess.check_output([sys.executable, __file__, "--observe", race, calls],
                                           env=env, text=True, timeout=30)
            cases.append(f"r {mode} {calls} " + " ".join(live.split()))
    (root / "cases").write_text("\n".join(cases))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]), sys.argv[3])
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--linker", required=True, type=Path)
        parser.add_argument("--clang", default=os.environ.get("CLANG") or shutil.which("clang-22") or "clang")
        args = parser.parse_args()
        with tempfile.TemporaryDirectory() as temp:
            collect(args.linker.resolve(), Path(temp), args.clang)
            subprocess.run(["lean", "-DwarningAsError=true", "--run",
                            "verification/DynMachineReplay.lean", temp], check=True)
