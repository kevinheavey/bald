"""Exercise unchanged glibc clients of changing private TLS and callback code."""
from contextlib import chdir
from dataclasses import replace
from pathlib import Path

from link_client_capture import Clients, Image
from link_client_controls import controls, descriptor
from link_dynamic_capture import Options
from link_dynamic_tls_indirect import build
from link_reference_tools import assemble, require, run

HOOKS = """
#ifdef DIRECT
# define START(n) __attribute__((visibility("hidden")))
# define FINISH(n) START(n)
#else
# define START(n) __attribute__((constructor(n))) static
# define FINISH(n) __attribute__((destructor(n))) static
#endif
static __thread volatile int state = INITIAL;
static __thread volatile int other = SPARE;
START(101) void add(void) { state += 6; }
START(102) void prod(void) { state *= 6; }
FINISH(104) void bump(void) { other += INCREMENT; }
FINISH(103) void report(void) {
    // The host observes the low byte after both finalizers ran.
    // Complete the TLS read before loading the write(2) arguments.
    int data = other;
    __asm__ volatile("" :: "m"(data) : "rax", "rdi", "rdx", "memory");
    long result;
    __asm__ volatile("syscall": "=a"(result): "a"(1L), "D"(1), "S"(&data), "d"(1):
                     "rcx", "r11", "memory");
}
int extra(int);
int value(void) { return extra(state); }
int shadow(void) { return other; }
"""

APP = """
int value(void);
int shadow(void);
int main(void) { return value()+BIAS+SECOND; }
"""


def compile_object(src, flags=()):
    build("gcc", "input.o", list(flags), src)
    return Path("input.o").read_bytes()


def leaf(n, name="extra"):
    obj = compile_object(f"int {name}(int n) {{ return n+{n}; }}")
    return Image(3, "functions", (obj,))


def hooks(initial=1, spare=5, increment=1, flags=(), rename=False, loader=True):
    src = HOOKS.replace("INITIAL", str(initial)).replace("SPARE", str(spare))
    if rename:
        src = src.replace("int shadow(", "int absent(")
    obj = compile_object(src.replace("INCREMENT", str(increment)), ["-ffunction-sections", *flags])
    return Image(1, "library", (obj,), (3,), loader=loader)


def app(dst, bias=0):
    text = APP.replace("BIAS", str(bias)).replace("SECOND", "shadow()" if dst else "0")
    obj = compile_object(text, ["-fPIE"])
    options = Options(now=bool(dst), relro=True, style="both", path="$ORIGIN")
    return Image(dst, "startup", (obj,), (1,), (3,), options=options)


def exercise(c):
    first = c.step(leaf(2), {})
    provider = c.step(hooks(), {})
    pie = c.step(app(2, 10), {2: (59, [6])})
    both = {0: (44, [6]), 2: (59, [6])}
    c.step(app(0), both)
    # The missing leaf breaks the intermediate DSO. Dropping shadow
    # breaks just the older client, after the newest client passed.
    c.step(leaf(3, "missing"), both, action="withhold")
    c.step(hooks(rename=True), both, action="withhold")
    c.step(leaf(4), {0: (46, [6]), 2: (61, [6])}, routes=("patch",))
    c.step(hooks(2), {0: (52, [6]), 2: (67, [6])})
    library = hooks(2, 7)
    same = {0: (52, [8]), 2: (69, [8])}
    patch = c.step(library, same, routes=("patch",))
    failed = c.step(replace(library, objects=library.objects*2), same, action="refuse")
    c.step(library, same, routes=("null",))
    c.step(app(2, 12), {0: (52, [8]), 2: (71, [8])})
    c.step(app(2, 13), {0: (52, [8]), 2: (72, [8])}, routes=("patch",))
    c.step(app(2, 13), {0: (52, [8]), 2: (72, [8])}, routes=("null",))
    return first, provider, pie, patch, failed


def models(c):
    for flags, loader, field in [
            (["-fno-plt"], True, "TLSLD"), (["-O0"], True, "TLSGD"),
            (["-O0", "-fno-plt"], True, "TLSGD"),
            (["-ftls-model=initial-exec"], False, "GOTTPOFF"),
            (["-mtls-dialect=gnu2"], False, "GOTPC32_TLSDESC")]:
        image = hooks(flags=flags, loader=loader)
        require("R_X86_64_"+field in run("readelf", "-Wr", "input.o"), ("wrong model", field))
        c.step(image, {0: (46, [6]), 2: (64, [6])})
        if field == "GOTPC32_TLSDESC":
            descriptor(c.p.ref, c.p.reference, image)
        updated = hooks(flags=flags, loader=loader, spare=8)
        c.step(updated, {0: (46, [9]), 2: (67, [9])}, routes=("patch",))


def routines(initial, reverse=False):
    job = hooks(initial, flags=["-DDIRECT"])
    calls = ("prod", "add") if reverse else ("add", "prod")
    assembly = f"""
.section .init,"ax",@progbits
call {calls[0]}
call {calls[1]}
.section .fini,"ax",@progbits
call bump
call report
"""
    fragments = Path(assemble("parts", assembly)).read_bytes()
    return replace(job, mode="language", objects=(*job.objects, fragments))


def direct(c):
    c.step(routines(1), {0: (46, [6]), 2: (64, [6])})
    c.step(routines(2), {0: (52, [6]), 2: (70, [6])}, routes=("patch",))
    c.step(routines(2, True), {0: (22, [6]), 2: (40, [6])})
    c.step(leaf(5), {0: (23, [6]), 2: (41, [6])}, routes=("patch",))


def history(p, tool):
    c = Clients(p)
    with chdir(p.root):
        snapshots = exercise(c)
        models(c)
        direct(c)
    c.replay(tool)
    controls(c.root, c.records, tool, *snapshots)
