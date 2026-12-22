"""Static executables from a C library's startup files, IFUNC and frames."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
import os
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import tempfile

from link_reference_tools import assemble, execute, named_sections, require, run, static_producers, symbols

# Apply the IRELATIVE records as a C library does, then exit with test().
START = """
    .globl _start
    _start:
        lea __rela_iplt_start(%rip),%rbx
        lea __rela_iplt_end(%rip),%r12
    1:  cmp %r12,%rbx
        jae 2f
        cmpl $37,8(%rbx)
        jne 3f
        call *16(%rbx)
        mov (%rbx),%rcx
        mov %rax,(%rcx)
        add $24,%rbx
        jmp 1b
    2:  call test
    3:  mov %eax,%edi
        mov $60,%eax
        syscall
"""

FIRST = """
    typedef int fn(void);
    #define PICK(name, value) \\
        static int name##_impl(void) { return value; } \\
        static __attribute__((used)) fn *name##_pick(void) { return name##_impl; }
    PICK(shared, 1) PICK(own, 2) PICK(soft, 4) PICK(quiet, 8)
    int shared(void) __attribute__((ifunc("shared_pick")));
    static int own(void) __attribute__((ifunc("own_pick")));
    extern fn soft;
    __asm__(".weak soft; .type soft,@gnu_indirect_function; .set soft,soft_pick");
    int quiet(void) __attribute__((visibility("hidden"), ifunc("quiet_pick")));
    extern fn copied, lazy;
    fn *table[] = { shared, own, soft, quiet, copied, lazy };
    fn *address(int);
    int test(void) {
        int sum = shared() + own() + soft() + quiet() + copied() + lazy(), all = 0;
        for (int i = 0; i < 6; i++) all += table[i]();
        for (int i = 0; i < 6; i++) if (i != 1 && table[i] != address(i)) return 90 + i;
        fn *volatile mine = own;
        if (mine != table[1]) return 80;
        return sum == 63 && all == 63 ? 42 : sum;
    }
"""

SECOND = """
    typedef int fn(void);
    extern fn shared, quiet, copied, lazy;
    static int strong(void) { return 4; }
    static __attribute__((used)) fn *strong_pick(void) { return strong; }
    int soft(void) __attribute__((ifunc("strong_pick")));
    fn *address(int i) {
        fn *const all[] = { shared, 0, soft, quiet, copied, lazy };
        return i == 0 ? shared : i == 4 ? copied : all[i];
    }
"""

COPIED = """
    .section .text.copied,"axG",@progbits,copied,comdat
    .weak copied
    .type copied,@gnu_indirect_function
    copied: lea 1f(%rip),%rax; ret
    1: mov $16,%eax; ret
    .size copied,.-copied
"""

LAZY = """
    static int lazy_impl(void) { return 32; }
    static __attribute__((used)) void *lazy_pick(void) { return lazy_impl; }
    int lazy(void) __attribute__((ifunc("lazy_pick")));
"""

MODELS = {
    "fixed": ["-fno-pie", "-O2"],
    "pic": ["-fPIC", "-O2"],
    "no-plt": ["-fPIC", "-fno-plt", "-O0"],
}


def compile_c(name, source, *flags):
    path = name + ".o"
    run("gcc", "-c", "-x", "c", "-ffreestanding", *flags, "-o", path, "-", source=source)
    return path


def link(tool, ref, out, args, check=True, timeout=300):
    if tool == "reference":
        run(ref, "-o", out, *args, timeout=timeout)
        if check:
            run(ref, "--check", out, *args, timeout=timeout)
    else:
        run(*tool, "-static", "--build-id=none", "-o", out, *args, timeout=timeout)
    return Path(out)


def damaged(ref, path, args, places):
    """The image check covers each byte of the given places."""
    data = path.read_bytes()
    for i, pos in enumerate(places):
        bad = bytearray(data)
        bad[pos] ^= 1
        name = f"{path}-bad-{i}"
        Path(name).write_bytes(bad)
        run(ref, "--check", name, *args, failure="image does not satisfy")


def records(path):
    """The slot and resolver of each IRELATIVE record, from the table."""
    data = path.read_bytes()
    [row] = named_sections(data, ".rela.iplt")
    off, size = struct.unpack_from("<QQ", data, row+24)
    out = [struct.unpack_from("<QQQ", data, p) for p in range(off, off+size, 24)]
    require(all(kind == 37 for _, kind, _ in out), "unexpected startup relocation")
    return off, [(slot, target) for slot, _, target in out]


def ifuncs(ref, producers):
    start = assemble("ifunc-start", START)
    copied = [assemble(f"ifunc-copied-{i}", COPIED) for i in range(2)]
    for model, flags in MODELS.items():
        first, second, lazy = (compile_c(f"ifunc-{model}-{name}", source, *flags)
                               for name, source in [("first", FIRST), ("second", SECOND), ("lazy", LAZY)])
        archive = f"ifunc-{model}.a"
        run("ar", "rcs", archive, lazy)
        # The strong definition of soft wins although it comes second.
        args = [start, first, copied[0], second, copied[1], archive]
        for name, tool in [("ref", "reference"), *producers.items()]:
            out = link(tool, ref, f"ifunc-{model}-{name}", args)
            execute(out, 42)
        for name, extra in [("gc", ["--gc-sections"]), ("indirect", ["--no-relax"])]:
            execute(link("reference", ref, f"ifunc-{model}-{name}", [*extra, *args]), 42)
        path = Path(f"ifunc-{model}-ref")
        off, rows = records(path)
        # Two definitions of soft and two of copied leave one row each.
        require(len(rows) == 6 and len(set(rows)) == 6 and len({s for s, _ in rows}) == 6,
                (model, rows))
        names = symbols(path)
        require({names[n][0] for n in ("shared_pick", "own_pick", "quiet_pick", "lazy_pick", "strong_pick")}
                < {target for _, target in rows}, (model, "wrong resolver"))
        data = path.read_bytes()
        [stubs] = named_sections(data, ".iplt")
        plt, = struct.unpack_from("<Q", data, stubs+24)
        damaged(ref, path, args, [off, off+8, off+16, off+24*5+16, plt+4, plt+6, plt+16*5+6])

    # Without a definition, GC leaves no table for the empty range.
    plain = assemble("ifunc-none", ".globl test; test: mov $42,%eax; ret")
    for name, tool in [("ref", "reference"), *producers.items()]:
        execute(link(tool, ref, f"ifunc-none-{name}", [start, plain]), 42)

    private = assemble("ifunc-private", ".globl __ifunc_local.0.1; __ifunc_local.0.1: ret")
    run(ref, "-o", "none", start, first, *copied, second, archive, private, failure="private IFUNC name")
    outside = assemble("ifunc-outside", """
        .globl test
        test: ret
        .data
        .globl bad
        .type bad,@gnu_indirect_function
        bad: .quad 0
    """)
    run(ref, "-o", "none", start, outside, failure="bad archive definition")
    run("as", "--64", "-o", "ifunc-stack.o", source="""
        .globl test
        test: jmp shared
        .section .note.GNU-stack,"x",@progbits
    """)
    run(ref, "-o", "none", start, "ifunc-stack.o", *args[1:], failure="unsupported stack request")
    require(not Path("none").exists(), "published a rejected IFUNC")


FRAMES = """
    .text
    .globl test, plain, throws, signal, odd
    test: .cfi_startproc
        push %rbx; .cfi_adjust_cfa_offset 8
        call plain; mov %eax,%ebx
        call throws; add %eax,%ebx
        call signal; lea (%rax,%rbx),%eax
        pop %rbx; ret
        .cfi_endproc
        .size test,.-test
    .section .text.plain,"ax",@progbits
    plain: .cfi_startproc; mov $2,%eax; ret; .cfi_endproc; .size plain,.-plain
    .section .text.throws,"ax",@progbits
    throws: .cfi_startproc
        .cfi_personality 0x9b,DW.ref.personality
        .cfi_lsda 0x1b,.Ltable
        mov $20,%eax; ret
        .cfi_endproc
        .size throws,.-throws
    .section .text.signal,"ax",@progbits
    signal: .cfi_startproc; .cfi_signal_frame; mov $20,%eax; ret; .cfi_endproc; .size signal,.-signal
    .section .text.odd,"ax",@progbits
    odd: .cfi_startproc; .cfi_return_column 3; mov $1,%eax; ret; .cfi_endproc; .size odd,.-odd
    .section .gcc_except_table,"a",@progbits
    .Ltable: .byte 0xff,0xff,1,0
    .globl personality
    .text
    personality: .cfi_startproc; mov $9,%eax; ret; .cfi_endproc; .size personality,.-personality
    .hidden DW.ref.personality
    .weak DW.ref.personality
    .section .data.rel.local.DW.ref.personality,"awG",@progbits,DW.ref.personality,comdat
    .p2align 3
    .type DW.ref.personality,@object
    .size DW.ref.personality,8
    DW.ref.personality: .quad personality
"""

END = """
    .section .eh_frame,"a",@progbits
    .p2align 2
    .long 0
"""


def unwind(path):
    """Functions, CIE augmentations and CFA programs, without addresses."""
    names = {addr: name for name, (addr, kind) in symbols(path).items() if kind in "Tt"}
    text = run("readelf", "--debug-dump=frames", path)
    require("Warning" not in text and "Invalid" not in text, (path, "damaged unwind table"))
    cies, rows, last = {}, [], None
    for block in re.split(r"\n\n+", text):
        lines = block.strip().splitlines()
        if not lines:
            continue
        if m := re.match(r"([0-9a-f]+) \S+ \S+ CIE", lines[0]):
            aug = re.search(r'Augmentation: +"(\w*)"', block)[1]
            column = re.search(r"Return address column: (\d+)", block)[1]
            cies[int(m[1], 16)] = aug, column
        elif m := re.search(r"FDE cie=([0-9a-f]+) pc=([0-9a-f]+)\.\.([0-9a-f]+)", lines[0]):
            cie, lo, hi = (int(x, 16) for x in m.groups())
            ops = tuple(re.sub(r" to [0-9a-f]+", "", x).strip() for x in lines[1:]
                        if "DW_CFA" in x and "nop" not in x)
            rows.append((names[lo], hi-lo, cies[cie], ops))
        elif "ZERO terminator" in block:
            last = len(rows)
    require(last in (None, len(rows)), (path, "records after the terminator"))
    return sorted(rows), last is not None


def frames(ref, producers):
    start = assemble("frame-start", START)
    general = assemble("frame-general", FRAMES)
    # An executable's registration object can come before its last CIE.
    simple = assemble("frame-simple", """
        .globl other
        other: .cfi_startproc; ret; .cfi_endproc; .size other,.-other
    """)
    end = assemble("frame-last", END)
    args = [start, general, simple, end]
    for label, extra, dropped in [("all", [], set()), ("gc", ["--gc-sections"], {"odd", "other"})]:
        want = None
        for name, tool in [("gnu", producers["gnu"]), ("ref", "reference"),
                           *((n, t) for n, t in producers.items() if n != "gnu")]:
            out = link(tool, ref, f"frames-{label}-{name}", [*extra, *args])
            execute(out, 42)
            got, ended = unwind(out)
            require(ended, (out, "missing terminator"))
            want = want or got
            require(got == want, (out, got, want))
        require({r[0] for r in want} == {"test", "plain", "throws", "signal", "odd", "other", "personality"} - dropped,
                want)
    path = Path("frames-all-ref")
    data = path.read_bytes()
    [row] = named_sections(data, ".eh_frame")
    off, size = struct.unpack_from("<QQ", data, row+24)
    damaged(ref, path, args, [off, off+4, off+size-1])

    # Change each field that locates or describes a record.
    raw = Path(general).read_bytes()
    [section] = named_sections(raw, ".eh_frame")
    [table] = named_sections(raw, ".rela.eh_frame")
    base, size = struct.unpack_from("<QQ", raw, section+24)
    rela, extent = struct.unpack_from("<QQ", raw, table+24)
    changes = []
    pos = 0
    while pos < size:
        length, back = struct.unpack_from("<II", raw, base+pos)
        changes += [(base+pos, 1), (base+pos+3, 0x7f)]
        if back == 0:
            letters = raw.index(b"z", base+pos)
            changes += [(base+pos+8, 9), (letters, 0x79), (letters+1, 0x51)]
            encoding = raw.index(b"\x1b", letters)
            changes += [(encoding, 0), (encoding, 0x1c)]
        else:
            changes += [(base+pos+4, raw[base+pos+4]+4), (base+pos+14, 1), (base+pos+16, 0x7f)]
        pos += 4+length
    for p in range(rela, rela+extent, 24):
        changes += [(p, raw[p]+1), (p+8, 1), (p+8, 4)]
    for value, (pos, byte) in enumerate(changes):
        bad = bytearray(raw)
        require(bad[pos] != byte, (pos, "unchanged frame control"))
        bad[pos] = byte
        name = f"frame-bad-{value}.o"
        Path(name).write_bytes(bad)
        run(ref, "-o", "none", start, name, end, failure="unwind record")
    require(not Path("none").exists(), "published a rejected frame")


def tls(ref):
    """Slots, block offsets and undefined weak names beside IFUNC."""
    start = assemble("tls-start", START)
    lazy = compile_c("tls-lazy", LAZY, "-O2")
    used = assemble("tls-used", """
        .globl test
        test:
            mov $var@tpoff,%rax
            cmp var@gottpoff(%rip),%rax      # still reads a slot
            jne 1f
            mov place(%rip),%rcx
            cmp $8,%rcx
            jne 1f
            mov $missing@tpoff,%rdx
            test %rdx,%rdx
            jne 1f
            sub $8,%rsp
            call lazy
            add $8,%rsp
            add $10,%eax
            ret
        1:  mov $1,%eax
            ret
        .weak missing
        .type missing,@tls_object
        .data
        .p2align 3
        place: .quad var@dtpoff
        .section .tdata,"awT",@progbits
        .p2align 3
        .quad 5
        .globl var
        .type var,@tls_object
        var: .quad 6
        .size var,8
    """)
    for name, extra in [("plain", []), ("gc", ["--gc-sections"]), ("indirect", ["--no-relax"])]:
        execute(link("reference", ref, f"tls-{name}", [*extra, start, used, lazy]), 42)
    slot = assemble("tls-weak-slot", """
        .globl test
        test: sub missing@gottpoff(%rip),%rax; ret
        .weak missing
        .type missing,@tls_object
    """)
    run(ref, "-o", "none", start, slot, lazy, failure="undefined weak TLS symbol")


BASIC = """
    #include <pthread.h>
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>
    static __thread int local = 5;
    static int order(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
    static void *worker(void *p) { local += *(int *)p; return (void *)(long)local; }
    int main(int argc, char **argv) {
        int xs[] = {5, 3, 9, 1};
        long sum = 0;
        qsort(xs, 4, sizeof *xs, order);
        char *text = malloc(100);
        strcpy(text, argc > 1 ? argv[1] : "hi");
        pthread_t ts[3];
        for (int i = 0; i < 3; i++) if (pthread_create(&ts[i], 0, worker, &xs[i])) return 1;
        for (int i = 0; i < 3; i++) { void *r; pthread_join(ts[i], &r); sum += (long)r; }
        printf("%s %d %d %d %d %ld %.3f\\n", text, xs[0], xs[1], xs[2], xs[3], sum, argc*1.5);
        free(text);
        return local;
    }
"""

# Cancellation unwinds through the registered frame table.
LIBRARY = """
    #define _GNU_SOURCE
    #include <errno.h>
    #include <locale.h>
    #include <math.h>
    #include <pthread.h>
    #include <setjmp.h>
    #include <signal.h>
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>
    #include <unistd.h>
    static __thread int depth = 3;
    __thread char room[70];
    static int cleaned, seen, order;
    static volatile int ready;
    static void *(*volatile copy)(void *, const void *, size_t) = memcpy;
    __attribute__((constructor)) static void before(void) { order = order*10+1; }
    __attribute__((destructor)) static void after(void) { printf("bye %d\\n", order); }
    static void leave(void) { order = order*10+2; }
    static void undo(void *p) { cleaned += *(int *)p; }
    static void *stuck(void *p) {
        depth += 4;
        pthread_cleanup_push(undo, &depth);
        ready = 1;
        for (;;) pause();
        pthread_cleanup_pop(0);
        return p;
    }
    static void on(int s) { seen = s; }
    static int cmp(const void *a, const void *b) {
        double x = *(const double *)a, y = *(const double *)b;
        return (x > y) - (x < y);
    }
    int main(void) {
        atexit(leave);
        double *xs = malloc(5000 * sizeof *xs);
        for (int i = 0; i < 5000; i++) xs[i] = (i*7919) % 5003 + 0.25;
        qsort(xs, 5000, sizeof *xs, cmp);
        for (int i = 1; i < 5000; i++) if (xs[i-1] > xs[i]) return 1;
        char a[300], b[300];
        memset(a, 'x', 299);
        a[299] = 0;
        copy(b, a, 300);
        pthread_t t;
        void *r;
        if (pthread_create(&t, 0, stuck, 0)) return 1;
        while (!ready) usleep(100);
        pthread_cancel(t);
        pthread_join(t, &r);
        signal(SIGUSR1, on);
        raise(SIGUSR1);
        FILE *f = tmpfile();
        fprintf(f, "%d %s\\n", 17, "words");
        rewind(f);
        int n;
        char w[9];
        if (fscanf(f, "%d %8s", &n, w) != 2) return 2;
        fclose(f);
        jmp_buf j;
        volatile int k = 0;
        if (setjmp(j) < 3) { k++; longjmp(j, k); }
        errno = 0;
        strtol("99999999999999999999", 0, 10);
        printf("%zu %d %d %d %d %s %d %s %.6f %s\\n", strlen(b), copy == memcpy, r == PTHREAD_CANCELED,
               cleaned, seen == SIGUSR1, w, n+k, strerror(errno), sqrt(xs[9]) + sin(xs[2]), setlocale(LC_ALL, "C"));
        return depth;
    }
"""

CXX = """
    #include <iostream>
    #include <map>
    #include <stdexcept>
    #include <string>
    #include <thread>
    thread_local std::string who = "main";
    int main() {
        std::map<std::string, int> m{{"b", 2}, {"a", 1}};
        std::thread t([&] { who = "t"; m[who] = 3; });
        t.join();
        try { throw std::runtime_error("oops"); }
        catch (const std::exception &e) { std::cout << e.what() << who; }
        for (auto &[k, v] : m) std::cout << ' ' << k << v;
        std::cout << std::endl;
        return 3;
    }
"""


# A destructor runs during the search, so both kinds of landing pad and
# the type table in the LSDA are read.
THROWS = """
    #include <cstdio>
    #include <stdexcept>
    struct Guard { ~Guard() { puts("cleanup"); } };
    __attribute__((noinline)) void thrower(int n) { Guard g; if (n) throw std::runtime_error("thrown"); }
    int main(int argc, char **) {
        try { thrower(argc); } catch (const std::exception &e) { puts(e.what()); return 3; }
        return 0;
    }
"""


def code_models(ref, producers, clang):
    """Each code model has its own widths and bases for the pointers to the
    code, the LSDA and the personality routine."""
    seen = set()
    jobs = []
    for cc in ("g++", clang):
        for model, pic in (("small", "-fno-pie"), ("medium", "-fno-pie"), ("medium", "-fPIE"),
                           ("large", "-fno-pie"), ("large", "-fPIE")):
            name = f"model-{Path(cc).name}-{model}{pic}"
            run(cc, "-c", "-O1", f"-mcmodel={model}", pic, "-x", "c++", "-o", name+".o", "-", source=THROWS)
            text = run("readelf", "--debug-dump=frames", name+".o")
            # The P encoding and its pointer, then L and R.
            words = re.search(r"Augmentation data: +([0-9a-f ]{20,})", text)[1].split()
            seen.add((words[0], *words[-2:]))
            args = driver_inputs("g++", name+".o")
            jobs += [(name+"-ref", "reference", ["--gc-sections", *args]), *((f"{name}-{n}", t, args) for n, t in producers.items())]
    require({("03", "03", "1b"), ("9c", "1c", "1c"), ("00", "00", "1c")} <= seen, ("missing encodings", seen))

    def one(job):
        name, tool, args = job
        out = link(tool, ref, name, args, check=name == f"model-{Path(clang).name}-large-fPIE-ref")
        got = subprocess.run([out.absolute()], capture_output=True, timeout=30)
        require((got.returncode, got.stdout, got.stderr) == (3, b"cleanup\nthrown\n", b""), (name, got))

    with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        list(pool.map(one, jobs))


def driver_inputs(cc, *args):
    """The search paths, libraries and files in the ld command of `cc -static`."""
    p = subprocess.run([cc, "-static", "-###", *args], capture_output=True, text=True, timeout=60,
                       env={**os.environ, "LC_ALL": "C"})
    require(p.returncode == 0, p.stderr)
    [command] = [line for line in p.stderr.splitlines() if re.match(r'\s*"?\S*(collect2|/ld)"? ', line)]
    out = []
    skip = False
    for word in shlex.split(command)[1:]:
        if skip:
            skip = False
        elif word in ("-plugin", "-m", "-o", "-z"):
            skip = True
        elif word.startswith(("-L", "-l")) or word in ("--start-group", "--end-group") or not word.startswith("-"):
            out.append(word)
        else:
            require(word.startswith(("-plugin-opt", "--build-id", "-static", "--hash-style", "--as-needed",
                                     "--eh-frame-hdr", "--no-as-needed", "--sysroot")), (word, "new driver option"))
    require("-lc" in out and any(Path(w).name == "crt1.o" for w in out), out)
    return out


def programs(ref, producers):
    jobs = []
    for name, cc, language, source, libs, code in [
        ("basic", "gcc", "c", BASIC, [], 5),
        ("library", "gcc", "c", LIBRARY, ["-lm"], 3),
        ("cxx", "g++", "c++", CXX, [], 3),
    ]:
        obj = f"{name}.o"
        run(cc, "-c", "-O2", "-ffunction-sections", "-x", language, "-o", obj, "-", source=source)
        args = driver_inputs(cc, obj, *libs)
        gnu = f"{name}-gnu"
        run(*producers["gnu"], "-static", "-o", gnu, *args)
        want = subprocess.run([Path(gnu).absolute()], capture_output=True, timeout=30)
        require(want.returncode == code and want.stdout and not want.stderr, (gnu, want))
        tools = [("ref", "reference", []), ("gc", "reference", ["--gc-sections"])]
        tools += [(n, t, []) for n, t in producers.items() if n != "gnu"]
        jobs += [(f"{name}-{label}", tool, [*extra, *args], want) for label, tool, extra in tools]

    def one(job):
        name, tool, args, want = job
        out = link(tool, ref, name, args, check=name == "basic-gc")
        got = subprocess.run([out.absolute()], capture_output=True, timeout=30)
        require((got.returncode, got.stdout, got.stderr) == (want.returncode, want.stdout, want.stderr), (name, got))

    with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        list(pool.map(one, jobs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("--bald")
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = Path(args.reference).absolute()
    producers = static_producers(args.bald and Path(args.bald).absolute())
    if shutil.which("ld.lld"):
        producers["lld"] = ["ld.lld"]
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        ifuncs(ref, producers)
        frames(ref, producers)
        tls(ref)
        programs(ref, producers)
        clang = Path(args.clang)
        code_models(ref, producers, str(clang.with_name(clang.name.replace("clang", "clang++", 1))))
    print("PASS: static glibc and C++ programs, IFUNC tables, unwind streams, code models and weak TLS")


if __name__ == "__main__":
    main()
