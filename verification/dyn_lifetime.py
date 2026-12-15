"""Replay native cyclic groups, shared dependencies and nested callbacks in Lean."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def graph(linker, path):
    def link(label, source, deps):
        obj = path / (label + ".o")
        out = path / (label + ".so")
        subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)
        args = [linker, "--hash-style=both", "-shared", "-z", "now", "-soname",
                out.name, "-rpath", "$ORIGIN", "-o", out, obj, "--no-as-needed"]
        if label != "bridge":
            args += ["-init", "_init", "-fini", "_fini"]
        subprocess.run([*args, *deps], check=True)
        return out

    bridge = link("bridge", """
.text
.globl notify
notify:
jmp *slot(%rip)
.data
.balign 8
.globl callback
callback:
slot:
.quad 0
""", [])

    def library(label, *deps):
        source = ""
        hooks = {"_init": label, "_fini": label.lower()}
        if label == "D":
            hooks.update({"_ctor": "E", "_dtor": "e"})
            source += """
.section .init_array,"aw",@init_array
.balign 8
.quad _ctor
.section .fini_array,"aw",@fini_array
.balign 8
.quad _dtor
"""
        for symbol, char in hooks.items():
            source += f"""
.text
.globl {symbol}
.hidden {symbol}
{symbol}:
mov ${ord(char)},%edi
jmp notify@PLT
"""
        return link(label, source, [*deps, bridge])

    c = library("C")
    a = library("A", c)
    b = library("B", c)
    stub = library("X")
    y = library("Y", stub)
    x = library("X", y)
    d = library("D", c)
    stub = library("L")
    n = library("N", stub)
    m = library("M", n)
    ring = library("L", m)
    return [a, b, c, d, x, y, ring, m, n, bridge]


def capture(path, script, triggers):
    rt = ct.CDLL(None)
    rt.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    rt.dlopen.restype = ct.c_void_p
    rt.dlclose.argtypes = [ct.c_void_p]
    rt.dlerror.restype = ct.c_char_p
    handles = {}
    nested = dict(pair.split("=") for pair in triggers.split(",") if pair)

    def apply(actions):
        for char in actions:
            name = char.upper()
            if char.isupper():
                handle = rt.dlopen(os.fsencode(path / (name + ".so")), os.RTLD_NOW)
                if not handle:
                    raise RuntimeError(rt.dlerror())
                handles.setdefault(name, []).append(handle)
            elif rt.dlclose(handles[name].pop()):
                raise RuntimeError(rt.dlerror())
            os.write(1, b"|")

    @ct.CFUNCTYPE(None, ct.c_int)
    def callback(value):
        try:
            os.write(1, bytes([value]))
            apply(nested.pop(chr(value), ""))
        except Exception:
            # ctypes otherwise swallows callback exceptions.
            os._exit(2)

    bridge = ct.CDLL(str(path / "bridge.so"))
    ct.c_void_p.in_dll(bridge, "callback").value = ct.cast(callback, ct.c_void_p).value
    apply(script)
    if any(handles.values()) or nested:
        raise RuntimeError("unbalanced script or unobserved trigger")


def retention(linker, path, env):
    # A real DSO handle associates the registrations with this mapping.
    # The driver joins the worker before it retries the final close.
    lib = r"""
#include <unistd.h>
extern int __cxa_atexit(void (*)(void *), void *, void *);
extern int __cxa_thread_atexit_impl(void (*)(void *), void *, void *);
extern void __cxa_finalize(void *);
static char token;
static void emit(void *p) {
    if (write(1, p, 1) != 1) _exit(22);
}
void init(void) {
    emit("I");
    if (__cxa_atexit(emit, "a", &token) || __cxa_atexit(emit, "b", &token)) _exit(23);
}
void reg_thread(void) {
    if (__cxa_thread_atexit_impl(emit, "x", &token) ||
        __cxa_thread_atexit_impl(emit, "y", &token)) _exit(24);
}
void fini(void) {
    __cxa_finalize(&token);
    emit("D");
}
"""
    host = r"""
#include <dlfcn.h>
#include <pthread.h>
#include <unistd.h>
#include <stdlib.h>
static void drop(void *h) {
    if (dlclose(h) || write(1, "|", 1) != 1) _exit(11);
}
static void *worker(void *h) {
    void (*install)(void) = dlsym(h, "reg_thread");
    if (!install) _exit(12);
    install();
    drop(h);
    return NULL;
}
int main(int argc, char **argv) {
    if (argc != 3) return 13;
    char mode = argv[2][0];
    void *h = dlopen(argv[1], RTLD_NOW | (mode == 'n' ? RTLD_NODELETE : 0));
    if (!h) return 14;
    if (mode == 't') {
        pthread_t t;
        if (pthread_create(&t, NULL, worker, h) || pthread_join(t, NULL)) return 15;
        if (write(1, "/", 1) != 1) return 16;
    } else drop(h);
    h = dlopen(argv[1], RTLD_NOW);
    if (!h) return 17;
    drop(h);
    return 0;
}
"""
    obj = path / "exit.o"
    dso = path / "exit.so"
    exe = path / "host"
    subprocess.run(["cc", "-fPIC", "-c", "-x", "c", "-", "-o", obj],
                   input=lib, text=True, check=True)
    subprocess.run(["cc", "-x", "c", "-", "-o", exe, "-pthread", "-ldl"],
                   input=host, text=True, check=True)
    traces = []
    for mode in ["ordinary", "nodelete", "thread", "flag"]:
        flags = ["-z", "nodelete"] if mode == "flag" else []
        subprocess.run([linker, "-shared", "-soname", dso.name, "-o", dso,
                        "-init", "init", "-fini", "fini", *flags, obj], check=True)
        tags = subprocess.check_output(["readelf", "-dW", dso], text=True)
        if ("NODELETE" in tags) != (mode == "flag"):
            raise RuntimeError("wrong emitted NODELETE flag")
        trace = subprocess.check_output([exe, dso, mode], text=True, env=env)
        traces.append(f"! {mode} {trace}")
    return traces


def run(linker, path):
    files = graph(linker, path)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    cases = []
    for script, triggers in [
            ("ABab", ""), ("BAba", ""), ("AACaacAa", ""),
            ("XxXx", ""), ("Yy", ""), ("Aa", "A=Aa"), ("Aa", "A=Bb"),
            ("Xx", "x=Yy"), ("Yy", "y=Xx"), ("XYxy", ""), ("YXyx", ""), ("Aa", "C=Bb"), ("Aa", "C=Aa"),
            ("Aa", "a=Aa"), ("Aa", "A=B,B=Aa,a=b"), ("ABab", "a=Bb"),
            ("LlMmNn", ""), ("LMNmln", ""), ("Ll", "M=Nn"),
            ("Dd", "D=Bb"), ("Dd", "E=Bb"), ("Dd", "e=Bb"), ("Dd", "d=Bb"),
            ("Dd", "D=B,e=b"), ("Dd", "D=Dd,e=Dd"),
            ("Aa", "a=Bb"), ("Aa", "A=B,a=b"), ("Xx", "X=Yy")]:
        trace = subprocess.check_output([sys.executable, __file__, "--capture", path,
                                         script, triggers], text=True, env=env)
        cases.append(f"{script} {triggers or '-'} {trace}")
    cases.extend(retention(linker, path, env))
    manifest = path / "lifetime.txt"
    lines = []
    for index, file in enumerate(files):
        bias = (index + 1) << 28
        symbols = subprocess.check_output(["nm", "-n", file], text=True)
        names = []
        for addr, kind in re.findall(r"^([0-9a-f]+) [tT] _(init|fini|ctor|dtor)$", symbols, re.M):
            char = {"init": file.stem, "fini": file.stem.lower(),
                    "ctor": "E", "dtor": "e"}[kind]
            names.append(f"{bias + int(addr, 16)}:{char}")
        lines.append(" ".join([str(file), str(bias), *names]))
    manifest.write_text("\n".join([*lines, "", *cases]) + "\n")
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynLifetimeReplay.lean", manifest], check=True)
    print(f"Checked {len(cases)} glibc lifetime traces and rejection cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--capture", type=Path)
    parser.add_argument("commands", nargs="*")
    args = parser.parse_args()
    if args.capture:
        capture(args.capture, *args.commands)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args.linker, Path(tmp))
