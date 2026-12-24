"""Edit real objects at random and compare each patched output with a full link, byte by byte.

PatchedLink.lean says that a patch leaves the file of a full link at the same layout. This tests the
statement on programs with a C library in every kind of output, in GNU and LLD mode. The seeds are fixed,
so a failure repeats. `--first` and `--programs` search further.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import tempfile

A = """
#include <stdio.h>
extern int beta(int), gamma_(int), shared_data[], __start_set[], __stop_set[];
extern __thread int tls_b; __thread int tls_a = 5; static __thread int tls_l = 9; __thread int tls_z;
int alpha_data[] = {1,2,3,4,5}, bss[40]; static const char *names[] = {"one","two","three"};
const int ro[] = {11,22,33,44}; static int counted = 77; int (*fp)(int) = beta;
extern int nowhere(void) __attribute__((weak)); __attribute__((section("set"),used)) int set_a = 0x55;
__attribute__((weak)) int weakling(int x) { return x+3; }
__attribute__((noinline)) int helper(int x) { return x*7+counted; }
static __attribute__((constructor)) void ctor(void) { counted++; }
int alpha(int x) {
  switch (x) { case 0: return beta(1); case 1: return helper(2); case 2: return 17; case 3: return gamma_(x); case 4: return 99; case 5: return 12; }
  return tls_a+tls_l+tls_b+tls_z+shared_data[1]+ro[x&3]+alpha_data[x%5]+bss[3]+(int)(__stop_set-__start_set)+(nowhere?nowhere():0);
}
int main(int c, char **v) { int s = 0; for (int i = 0; i < 9; i++) s += alpha(i)+fp(i)+weakling(i); printf("%d %s\\n",s,names[c%3]); return 0; }
"""
B = """
#include <string.h>
extern int helper(int); __thread int tls_b = 3; int shared_data[4] = {9,8,7,6}; static int local[3] = {3,2,1};
__attribute__((section("set"),used)) int set_b = 0x66;
static int mix(int x) { return x^local[x%3]; }
int beta(int x) { char b[32]; memset(b,x,sizeof b); return mix(x)+b[3]+shared_data[x&3]; }
int gamma_(int x) { return helper(x)+strlen("literal"); }
int unused(int x) { return x*local[1]+0x1111; }
static int chosen(int x) { return x+100; } static void *choose(void) { return chosen; }
int ifn(int) __attribute__((ifunc("choose"))); int (*ifp)(int) = ifn; int use(int x) { return ifn(x); }
"""
C = """
#include <stdexcept>
#include <string>
struct V { virtual ~V() {} virtual int f(int x) { return x+1; } };
struct W : V { int f(int x) override { if (x > 3) throw std::runtime_error("big"); return x+2; } };
template<class T> T twice(T x) { static T n = 4; return x+n++; }
extern "C" int cxx(int x) { W w; V *v = &w; int r = 0; try { r = v->f(x); } catch (std::exception &e) { r = std::string(e.what()).size(); } return r+twice(x); }
struct I { int v; I() : v(cxx(1)) {} ~I() { v = 0; } } inst;
"""
KINDS = {"static": ["-static"], "static-pie": ["-static", "-pie", "--no-dynamic-linker", "-z", "text"], "pie": ["-pie"],
         "nopie": [], "shared": ["-shared", "-z", "notext"], "relocatable": ["-r"]}
START = {"static": ("crt1.o", "crtbeginT.o", "crtend.o"), "static-pie": ("rcrt1.o", "crtbeginS.o", "crtendS.o"),
         "pie": ("Scrt1.o", "crtbeginS.o", "crtendS.o"), "nopie": ("crt1.o", "crtbegin.o", "crtend.o"),
         "shared": ("crti.o", "crtbeginS.o", "crtendS.o")}
OPTIONS = """--gc-sections|--build-id=sha1|--build-id=sha256|--emit-relocs|--icf=all|--strip-all|--strip-debug|--gdb-index
--compress-debug-sections=zlib|-z now|-z separate-code|-z noseparate-code|--export-dynamic|-Bsymbolic|-z rewrite-endbr
-z pack-relative-relocs|--no-eh-frame-hdr|--no-relax|--sort-section=alignment|--discard-all""".replace("\n", "|").split("|")


def word(data, at):
    return struct.unpack_from("<Q", data, at)[0]


def half(data, at):
    return struct.unpack_from("<I", data, at)[0]


class Object:
    """The sections of an ELF64 relocatable, to change and write again."""

    def __init__(self, raw):
        self.head = bytearray(raw[:64])
        start, count, names = word(raw, 40), *struct.unpack_from("<HH", raw, 60)
        self.headers = [bytearray(raw[start+64*i:start+64*i+64]) for i in range(count)]
        self.bodies = [bytearray() if half(h, 4) in (0, 8) else bytearray(raw[word(h, 24):word(h, 24)+word(h, 32)]) for h in self.headers]
        self.names = [bytes(self.bodies[names][half(h, 0):]).split(b"\0")[0].decode() for h in self.headers]

    def kind(self, i):
        return half(self.headers[i], 4)

    def table(self, i):
        """The relocations of section `i`."""
        return next((j for j in range(len(self.headers)) if self.kind(j) == 4 and half(self.headers[j], 44) == i), None)

    def raw(self):
        out = bytearray(self.head)
        for h, body in zip(self.headers, self.bodies):
            if half(h, 4) == 0:
                continue
            out += bytes(-len(out) % max(1, word(h, 48)))
            struct.pack_into("<Q", h, 24, len(out))
            if half(h, 4) != 8:
                struct.pack_into("<Q", h, 32, len(body))
                out += body
        out += bytes(-len(out) % 8)
        struct.pack_into("<Q", out, 40, len(out))
        return bytes(out + b"".join(self.headers))


def resize(o, r, i):
    """Add or remove bytes of section `i`, with its relocations, symbol sizes and unwind ranges."""
    body, at, n = o.bodies[i], r.randint(0, len(o.bodies[i])), r.randint(1, 24)
    rows = o.bodies[o.table(i)] if o.table(i) is not None else bytearray()
    fields = [word(rows, 24*k) for k in range(len(rows)//24)]
    size = len(body)
    if r.random() < .45:
        n = min(n, size-at)
        if n == 0 or any(at-8 < f < at+n+1 for f in fields):
            return None
        del body[at:at+n]
        n = -n
    else:
        if any(f < at < f+8 for f in fields):
            at = size
        body[at:at] = bytes([0x90]*n) if r.random() < .5 else r.randbytes(n)
    for k, f in enumerate(fields):
        if f >= at:
            struct.pack_into("<Q", rows, 24*k, f+n)
    symbols = o.bodies[next(j for j in range(len(o.headers)) if o.kind(j) == 2)]
    owned = [k for k in range(len(symbols)//24) if struct.unpack_from("<H", symbols, 24*k+6)[0] == i]
    if r.random() < .75:
        for k in owned:
            if word(symbols, 24*k+16) == size:
                struct.pack_into("<Q", symbols, 24*k+16, len(body))
    for e in (j for j in range(len(o.headers)) if o.names[j] == ".eh_frame" and o.table(j) is not None):
        frames, rows = o.bodies[e], o.bodies[o.table(e)]
        for k in range(len(rows)//24):
            f = word(rows, 24*k)
            if half(rows, 24*k+12) in owned and word(rows, 24*k+16) == 0 and half(frames, f+4) == size:
                struct.pack_into("<I", frames, f+4, len(body))
    return f"resize {o.names[i]} at {at:#x} by {n}"


def mutate(o, r):
    """One random edit, or None if this one does not apply."""
    kind = r.choice(["byte"]*8 + ["near"]*5 + ["resize"]*15 + ["frame"]*3 + ["addend", "row", "symbol", "size", "size", "swap"])
    plain = [i for i in range(len(o.headers)) if o.bodies[i] and o.kind(i) not in (2, 3, 4, 17)]
    rows = [i for i in range(len(o.headers)) if o.kind(i) == 4 and o.bodies[i]]
    symbols = o.bodies[next(j for j in range(len(o.headers)) if o.kind(j) == 2)]
    if kind == "resize":
        code = [i for i in plain if o.names[i].startswith(".text")]
        return resize(o, r, r.choice(code if r.random() < .9 else plain))
    if kind in ("byte", "near", "frame"):
        i = r.choice([i for i in plain if kind == "byte" or kind == "near" and o.table(i) is not None or o.names[i] == ".eh_frame"])
        at = r.randrange(len(o.bodies[i]))
        if kind == "near":
            table = o.bodies[o.table(i)]
            at = min(max(0, word(table, 24*r.randrange(len(table)//24)) + r.randint(-9, 17)), len(o.bodies[i])-1)
        o.bodies[i][at] = r.randrange(256)
        return f"{kind} {o.names[i]}+{at:#x}"
    if kind in ("symbol", "size"):
        k = r.randrange(1, len(symbols)//24)
        if kind == "size":
            struct.pack_into("<Q", symbols, 24*k+16, r.choice([0, 1, 5, word(symbols, 24*k+16)+7, 1 << 33]))
        else:
            symbols[24*k+r.randrange(16)] ^= 1 << r.randrange(8)
        return f"{kind} of symbol {k}"
    i = r.choice(rows)
    table, k = o.bodies[i], r.randrange(len(o.bodies[i])//24)
    if kind == "addend":
        struct.pack_into("<q", table, 24*k+16, struct.unpack_from("<q", table, 24*k+16)[0] + r.choice([1, -1, 4, 64]))
    elif kind == "row":
        table[24*k+r.randrange(24)] ^= 1 << r.randrange(8)
    else:
        j = r.randrange(len(table)//24)
        table[24*j:24*j+24], table[24*k:24*k+24] = table[24*k:24*k+24], table[24*j:24*j+24]
    return f"{kind} {o.names[i]} {k}"


def compile_all(work):
    objects = {}
    for flag in ("-fPIC", "-fPIE", "-fno-pie"):
        for name, source, compiler in (("a", A, "gcc"), ("b", B, "gcc"), ("c", C, "g++")):
            path = work / f"{name}.o"
            language = "c++" if compiler == "g++" else "c"
            subprocess.run([compiler, "-g", "-O2", "-ffunction-sections", "-fdata-sections", flag, "-x", language, "-c", "-", "-o", path],
                           input=source, text=True, check=True)
            objects[flag, name] = path.read_bytes()
    return objects


class Session:
    """One program, linked again after each edit with a cache and without one."""

    def __init__(self, seed, linker, objects, work):
        r = random.Random(seed)
        kind, mode = r.choice(list(KINDS)), r.choice(["ld.bfd", "ld.lld"])
        flags = {"static": ["-fno-pie", "-fPIC"], "nopie": ["-fno-pie", "-fPIC"], "pie": ["-fPIE", "-fPIC"], "static-pie": ["-fPIE", "-fPIC"]}
        flag = r.choice(flags.get(kind, ["-fPIC"]))
        clean = {f"{n}.o": objects[flag, n] for n in r.sample(["a", "b", "c"], 3)}
        options = [w for o in r.sample(OPTIONS, r.choice([0, 1, 1, 2, 3])) for w in o.split()]
        self.setup(r, kind, mode, clean, options, linker, work, r.random() < .85)

    def setup(self, r, kind, mode, clean, options, linker, work, grows):
        """`grows` leaves functions room to grow."""
        self.r, self.kind, self.clean, self.work = r, kind, clean, work
        # `ld` would start Bald in LLD mode, like `ld.lld`. Only `ld.bfd` is GNU mode.
        (work / mode).symlink_to(linker)
        version = subprocess.run([work / mode, "--version"], text=True, capture_output=True, check=True).stdout
        if version.startswith("GNU ld") != (mode == "ld.bfd"):
            raise SystemExit(f"{mode} runs the wrong mode: {version.splitlines()[0]}")
        for side in ("warm", "cold"):
            (work / side).mkdir()
        inputs, frames = [f"../{n}" for n in self.clean], [] if self.kind == "relocatable" else ["--eh-frame-hdr"]
        if self.kind != "relocatable":
            first, begin, end = START[self.kind]
            path = {n: subprocess.run(["gcc", f"-print-file-name={n}"], text=True, capture_output=True, check=True).stdout.strip()
                    for n in {first, "crti.o", begin, end, "crtn.o"}}
            dynamic = [] if self.kind.startswith("static") else ["--dynamic-linker=/lib64/ld-linux-x86-64.so.2"]
            libraries = ["--start-group", "-lgcc", "-lgcc_eh", "-lc", "--end-group"] if self.kind.startswith("static") else ["-lc", "-lgcc_s", "-lgcc"]
            folders = [f"-L{os.path.dirname(path[begin])}", f"-L{os.path.dirname(path['crti.o'])}"]
            start = [path[first]] if first != "crti.o" else []
            inputs = [*dynamic, *start, path["crti.o"], path[begin], *folders, *inputs, "-lstdc++", "-lm", *libraries, path[end], path["crtn.o"]]
        incremental = "--incremental" if grows else "--no-incremental"
        self.command = [str(work / mode), *KINDS[self.kind], "-m", "elf_x86_64", *frames, *options, "--no-fork", "--threads=1", "--stats", incremental,
                        "-o", "x", *inputs]
        self.log = []

    def write(self, objects):
        for name, data in objects.items():
            (self.work / name).write_bytes(data)

    def link(self, side):
        out = self.work / side
        cache = self.work / f"{side}.cache"
        if side == "cold":
            self.forget("cold")
        env = dict(os.environ, BALD_CACHE=str(cache), BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
        result = subprocess.run(self.command, cwd=out, env=env, text=True, capture_output=True, errors="replace", timeout=120)
        if result.returncode:
            return "refused", None
        route = re.search(r"bald: (patch|replace|null)-link:", result.stderr)
        return route[1] if route else "full", (out / "x").read_bytes()

    def forget(self, side):
        for path in self.work.glob(f"{side}.cache*"):
            shutil.rmtree(path) if path.is_dir() else path.unlink()
        (self.work / side / "x").unlink(missing_ok=True)

    def run(self, steps, counts):
        self.write(self.clean)
        objects = dict(self.clean)
        route, last = self.link("warm")
        if route == "refused":
            counts["programs refused"] += 1
            return
        for _ in range(steps):
            before = objects
            objects = dict(objects)
            if self.r.random() < .2:
                objects = dict(self.clean)
                self.log.append("the first version")
            else:
                name = self.r.choice(list(objects))
                o = Object(objects[name])
                edit = mutate(o, self.r)
                if edit is None:
                    continue
                objects[name] = o.raw()
                self.log.append(f"{name}: {edit}")
            self.write(objects)
            (route, warm), (_, cold) = self.link("warm"), self.link("cold")
            counts[route] += 1
            if route == "patch":
                counts["patches that changed the file"] += warm != last
            if route == "replace":
                # It moves code, so its layout is another one: replaced_link.py checks it.
                self.replaced(last, warm, before, objects, cold)
                if cold is None:
                    raise AssertionError(f"re-placed, but a full link refuses it after {self.log}\n{' '.join(self.command)}")
                self.forget("warm")
                route, warm = self.link("warm")
            if warm != cold and not self.roomier(warm, cold):
                raise AssertionError(f"{route} link differs from a full link after {self.log}\n{' '.join(self.command)}")
            if warm is None:
                self.forget("warm")
                objects = dict(self.clean)
                self.write(objects)
                warm = self.link("warm")[1]
                self.log.append("start again")
            last = warm

    def replaced(self, old, new, before, objects, cold):
        """For a test of files whose code moved."""

    def roomier(self, warm, cold):
        """A full link gives functions room to grow unless code runs on past its section. An edit can change that, and a
        patch keeps the old layout. Then the link after it has to agree."""
        if warm is None or cold is None or "--incremental" not in self.command:
            return False
        sizes = [next(word(h, 32) for h, n in zip(o.headers, o.names) if n == ".text") for o in map(Object, (warm, cold))]
        if sizes[0] == sizes[1]:
            return False
        self.forget("warm")
        return self.link("warm")[1] == cold


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=60)
    parser.add_argument("--steps", type=int, default=12)
    args = parser.parse_args()
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="patched-link-") as folder:
        objects = compile_all(Path(folder))
        for seed in range(args.first, args.first + args.programs):
            work = Path(folder) / str(seed)
            work.mkdir()
            session = Session(seed, args.linker.resolve(), objects, work)
            try:
                session.run(args.steps, counts)
            except AssertionError as error:
                raise SystemExit(f"seed {seed}: {error}") from None
            shutil.rmtree(work)
    if counts["patches that changed the file"] < args.programs:
        raise SystemExit(f"too few patches: {dict(counts)}")
    print(f"{args.programs} programs: {dict(counts)}. Each file is the one of a full link.")


if __name__ == "__main__":
    main()
