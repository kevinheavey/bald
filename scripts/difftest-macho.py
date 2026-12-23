#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Differential linker fuzzing for Mach-O: random multi-TU programs linked by
bald and by ld64.lld must agree on what every instruction in __text REFERS TO,
and on the bytes and pointers of every data section, once each image's own
layout is accounted for.

Addresses are resolved through each image's own section table into
<segment,section+offset>. Both linkers get `-ignore_optimization_hints`, so
LOH relaxation is not tested here.

The generator has no weak or common symbols: ld64.lld discards a losing weak
definition's atom where bald keeps its bytes, and relaxes local GOT loads to
adrp+add where bald keeps the indirection. Both are legitimate.

Usage: difftest-macho.py [iterations] [--seed N] [--bald PATH] [--keep]

Without an Apple SDK, the programs link against the repository's stub of
libSystem. Exits 77 without clang's arm64-apple target or llvm-objdump. The
reference is the pinned toolchain's ld64.lld (scripts/reference_lld.py).
"""
import os, random, re, shutil, struct, subprocess, sys, tempfile

from reference_lld import reference_lld
from script_support import nothing_checked

# Compared with LLD's links, which leave no slack for relinks.
os.environ["BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL"] = "0"

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = os.path.join(ROOT, "target", "release", "bald")
TARGET = "arm64-apple-macos11"
STUB_SDK = os.path.join(ROOT, "verification", "macho_link_programs", "sdk")
LINK_FLAGS = ["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0",
              "-e", "_main", "-ignore_optimization_hints"]


def find_tool(name):
    path = shutil.which(name)
    if path or sys.platform != "darwin":
        return path
    found = subprocess.run(["xcrun", "--find", name], capture_output=True, text=True)
    return found.stdout.strip() if found.returncode == 0 else None


OBJDUMP = find_tool("llvm-objdump")


def system_libs():
    """`-lSystem` plus the SDK lib dir: bald, like ld64, refuses an executable
    that does not link libSystem, so both linkers get the same explicit libs."""
    root = STUB_SDK
    if shutil.which("xcrun"):
        sdk = subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True, check=True)
        root = sdk.stdout.strip()
    return ["-lSystem", "-L", f"{root}/usr/lib"]


LC_SEGMENT_64 = 0x19
MH_MAGIC_64 = 0xFEEDFACF


def macho_sections(path):
    """`segment,section` -> (vmaddr, size, file offset or None), read from the load commands."""
    d = open(path, "rb").read()
    if len(d) < 32 or struct.unpack_from("<I", d, 0)[0] != MH_MAGIC_64:
        raise ValueError("not a 64-bit little-endian Mach-O")
    ncmds = struct.unpack_from("<I", d, 16)[0]
    off, out = 32, {}
    for _ in range(ncmds):
        cmd, cmdsize = struct.unpack_from("<II", d, off)
        if cmdsize == 0:
            break
        if cmd == LC_SEGMENT_64:
            nsects = struct.unpack_from("<I", d, off + 64)[0]
            for i in range(nsects):
                b = off + 72 + i * 80
                sect = d[b:b + 16].rstrip(b"\0").decode("ascii", "replace")
                seg = d[b + 16:b + 32].rstrip(b"\0").decode("ascii", "replace")
                addr, size = struct.unpack_from("<QQ", d, b + 32)
                offset, = struct.unpack_from("<I", d, b + 48)
                zero_fill = d[b + 64] in (1, 12, 18)  # S_ZEROFILL, S_GB_ZEROFILL, S_THREAD_LOCAL_ZEROFILL
                out[f"{seg},{sect}"] = (addr, size, None if zero_fill else offset)
        off += cmdsize
    return out


def symbolic(secs, addr):
    for name, (a, size, _offset) in secs.items():
        if a <= addr < a + max(size, 1):
            return f"<{name}+{addr - a:#x}>"
    return f"<abs {addr:#x}>"


# Linkers may order their own pointer tables differently; __text resolves
# through them, and the bound names are compared below.
SYNTHETIC = {"__got", "__la_symbol_ptr", "__nl_symbol_ptr", "__auth_got"}


def data_contents(path):
    """Every section outside __TEXT, as bytes with each pointer replaced by its target."""
    secs = macho_sections(path)
    image = open(path, "rb").read()
    fixups = {}
    for table in ("--rebase", "--bind"):
        dump = subprocess.run([OBJDUMP, "--macho", table, path], capture_output=True, text=True, check=True).stdout
        for line in dump.splitlines():
            f = line.split()
            if len(f) >= 4 and f[0].startswith("__") and f[2].startswith("0x"):
                fixups[int(f[2], 16)] = f"import {f[-1]}" if table == "--bind" else None
    out = {}
    for name, (addr, size, offset) in secs.items():
        if name.startswith("__TEXT,") or name.split(",")[1] in SYNTHETIC:
            continue
        if offset is None:
            out[name] = [f"{size} zero bytes"]
            continue
        words, at = [], 0
        while at < size:
            if addr + at in fixups:
                value, = struct.unpack_from("<Q", image, offset + at)
                words.append(f"+{at:#x}: {fixups[addr + at] or symbolic(secs, value)}")
                at += 8
            else:
                words.append(f"+{at:#x}: {image[offset + at]:02x}")
                at += 1
        out[name] = words
    return out


ADDR_RE = re.compile(r"0x([0-9a-f]{6,16})")
LEAD_RE = re.compile(r"^\s*[0-9a-f]+:\s*")
ADRP_RE = re.compile(r"^adrp\s+(\w+),\s*-?\d+\s*;\s*0x([0-9a-f]+)$")
ADD_RE = re.compile(r"^add\s+(\w+),\s+(\w+),\s+#(0x[0-9a-f]+|\d+)$")
# Any base+displacement operand, whatever the mnemonic. Enumerating the
# load/store family missed ldrsb and would have missed the next one too;
# matching the ADDRESSING FORM covers ldr/ldrb/ldrsb/ldrh/str/... alike.
BASE_DISP_RE = re.compile(r"\[(\w+)(?:,\s*#(0x[0-9a-f]+|\d+))?\]")


def normalized_text(path):
    """__text disassembly reduced to what it MEANS.

    Three layout-dependent things are resolved away, and nothing else:

      - branch/call targets, via each image's own section table
      - `adrp` page bases, which are meaningless alone
      - the `add`/`ldr` immediate that COMPLETES an adrp pair — an ARM64
        address is computed across two instructions, so the pair is
        reconstructed (page + offset) and reported as one resolved target
        rather than two layout-dependent numbers

    `--no-symbolic-operands` is essential: bald emits far fewer local symbols
    than ld64.lld, so symbolised output would compare symbol tables.
    """
    secs = macho_sections(path)

    def sym(addr):
        return symbolic(secs, addr)

    r = subprocess.run([OBJDUMP, "--macho", "-d", "--no-show-raw-insn",
                        "--no-symbolic-operands", "--section=__TEXT,__text", path],
                       capture_output=True)
    out, page = [], {}
    for line in r.stdout.decode("utf8", "replace").splitlines():
        # `--macho -d --section=` prints the disassembly, then repeats it under
        # a "Contents of" header. Harmless (both sides doubled) but it doubled
        # the work and put a header line in the instruction stream.
        if line.startswith("Contents of"):
            break
        s = LEAD_RE.sub("", line.strip())
        if not s or s.endswith(":") or s.startswith("Disassembly"):
            continue
        s = s.replace("\t", " ")
        s = re.sub(r"\s+", " ", s)

        m = ADRP_RE.match(s)
        if m:
            page[m.group(1)] = int(m.group(2), 16)
            out.append(f"adrp {m.group(1)}, PAGE")
            continue
        m = ADD_RE.match(s)
        if m and m.group(1) == m.group(2) and m.group(2) in page:
            tgt = page.pop(m.group(2)) + int(m.group(3), 0)
            out.append(f"add {m.group(1)}, ADRP_PAIR {sym(tgt)}")
            continue
        m = BASE_DISP_RE.search(s)
        if m and m.group(1) in page:
            tgt = page.pop(m.group(1)) + int(m.group(2) or "0", 0)
            s = s[:m.start()] + f"[ADRP_PAIR {sym(tgt)}]" + s[m.end():]
            out.append(s)
            continue
        out.append(ADDR_RE.sub(lambda mm: sym(int(mm.group(1), 16)), s))
    if r.returncode or not out:
        raise RuntimeError(f"{OBJDUMP} did not disassemble {path}: {r.stderr.decode('utf8', 'replace')[:200]}")
    return out


def gen_program(rng, d):
    """Cross-TU calls and data references, COMDAT-ish duplicated inlines,
    string literals, and static data — the paths a linker actually resolves."""
    ntu = rng.randint(2, 6)
    nshared = rng.randint(1, 4)
    hdr = []
    for c in range(nshared):
        k = rng.randrange(1, 97)
        hdr.append(f"static inline int shared_{c}(int x){{ return x*{k} + {c}; }}")
    open(os.path.join(d, "sh.h"), "w").write("\n".join(hdr) + "\n")

    names = []
    for t in range(ntu):
        src = ['#include "sh.h"']
        fn = f"tu{t}_fn"
        names.append(fn)
        lit = "".join(rng.choice("abcdefghijklmnop") for _ in range(rng.randint(3, 12)))
        src.append(f'static const char s{t}[] = "{lit}";')
        src.append(f"int g{t} = {rng.randrange(0, 9999)};")
        src.append(f"static const int tbl{t}[4] = {{{rng.randrange(1,99)},2,3,4}};")
        # Pointers to this unit's data, in writable and constant sections, and to
        # another unit's function.
        other = rng.randrange(ntu)
        src.append(f"int tu{other}_fn(int);")
        zeros = rng.randint(1, 9)
        src.append(f"int zero{t}[{zeros}];")
        src.append(f"int *at{t}[2] = {{&g{t}, &zero{t}[{rng.randrange(zeros)}]}};")
        src.append(f"int (*const call{t})(int) = tu{other}_fn;")
        body = [f"int a = x + g{t} + *at{t}[x & 1] + (call{t} == 0);"]
        for c in range(nshared):
            body.append(f"a += shared_{c}(x + {c});")
        body.append(f"a += tbl{t}[x & 3];")
        if t + 1 < ntu:
            src.append(f"int tu{t+1}_fn(int);")
            body.append(f"a += tu{t+1}_fn(x >> 1);")
        body.append(f"a += (int)s{t}[0];")
        src.append(f"int {fn}(int x){{ {' '.join(body)} return a; }}")
        open(os.path.join(d, f"t{t}.c"), "w").write("\n".join(src) + "\n")

    main = ['#include "sh.h"']
    for n in names:
        main.append(f"int {n}(int);")
    calls = " + ".join(f"{n}({i+1})" for i, n in enumerate(names))
    main.append(f"int main(void){{ return ({calls}) & 0x7f; }}")
    open(os.path.join(d, "main.c"), "w").write("\n".join(main) + "\n")
    return [f"t{t}.c" for t in range(ntu)] + ["main.c"]


def compare(bald_out, lld_out):
    a, b = data_contents(bald_out), data_contents(lld_out)
    if not any("import" not in word and "<" in word for words in b.values() for word in words):
        raise RuntimeError(f"no pointer found in the data of {lld_out}")
    if a.keys() != b.keys():
        return [f"data sections differ: bald {sorted(a)} vs lld {sorted(b)}"]
    for name in a:
        if a[name] != b[name]:
            x, y = next(((x, y) for x, y in zip(a[name], b[name]) if x != y), (f"{len(a[name])} items", f"{len(b[name])}"))
            return [f"{name} differs: bald {x!r} vs lld {y!r}"]
    a, b = normalized_text(bald_out), normalized_text(lld_out)
    if a == b:
        return []
    if len(a) != len(b):
        return [f"__text line count differs: bald {len(a)} vs lld {len(b)}"]
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return [f"__text differs at line {i}: bald {x!r} vs lld {y!r}"]
    return []


def main():
    iters = int(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith("-") else 30
    seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
    bald = sys.argv[sys.argv.index("--bald") + 1] if "--bald" in sys.argv else BALD
    keep = "--keep" in sys.argv
    if not os.path.exists(bald):
        sys.exit(f"build the release binary first ({bald} missing)")
    probe = subprocess.run(["clang", "-target", TARGET, "-c", "-x", "c", "-",
                            "-o", os.devnull], input=b"int f(void){return 0;}",
                           capture_output=True)
    if probe.returncode != 0 or OBJDUMP is None:
        nothing_checked(f"needs clang -target {TARGET} and llvm-objdump")

    from concurrent.futures import ThreadPoolExecutor

    rng = random.Random(seed)
    root = tempfile.mkdtemp(prefix="bald-diffmacho-")
    bad = 0
    skipped = 0
    lld = [reference_lld("ld64.lld")]
    libs = system_libs()
    generated = []
    for it in range(iters):
        d = os.path.join(root, f"it{it}")
        os.makedirs(d, exist_ok=True)
        srcs = gen_program(rng, d)
        opt = rng.choice(["-O0", "-O1", "-O2"])
        generated.append((it, d, srcs, opt))

    def run_iter(item):
        it, d, srcs, opt = item
        objs = []
        for s in srcs:
            o = os.path.join(d, s.replace(".c", ".o"))
            if subprocess.run(["clang", "-target", TARGET, opt, "-c", s, "-o", o],
                              cwd=d, capture_output=True).returncode != 0:
                return ("skip", None)
            objs.append(o)
        be, le = os.path.join(d, "bald.out"), os.path.join(d, "lld.out")
        rl = subprocess.run(lld + LINK_FLAGS + ["-o", le] + objs + libs, capture_output=True)
        if rl.returncode != 0:
            return ("skip", rl.stderr.decode("utf8", "replace")[:300])
        rb = subprocess.run([bald, "--no-fork"] + LINK_FLAGS + ["-o", be] + objs + libs,
                            capture_output=True)
        if rb.returncode != 0:
            msg = (f"[{it}] bald FAILED where ld64.lld succeeded ({opt})\n"
                   f"     {rb.stderr.decode('utf8', 'replace')[:200]}")
            return ("fail_msg", msg)
        try:
            diffs = compare(be, le)
        except ValueError as e:
            return ("fail_msg", f"[{it}] bald produced an unparseable image: {e}")
        if diffs:
            return ("mismatch", diffs)
        return ("ok", None)

    workers = min(4, os.cpu_count() or 4, max(1, iters))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(run_iter, generated))
    for (it, d, _srcs, opt), (kind, payload) in zip(generated, results):
        if kind == "skip":
            skipped += 1
            if payload:
                print(f"[{it}] ld64.lld declined: {payload}")
            continue
        if kind == "fail_msg":
            print(payload)
            bad += 1
            continue
        if kind == "mismatch":
            bad += 1
            keep = True
            print(f"[{it}] MISMATCH ({opt}), inputs in {d}")
            for m in payload:
                print(f"     {m}")
        if (it + 1) % 10 == 0:
            print(f"[{it+1}/{iters}] " + ("ok" if not bad else f"{bad} bad"))
            sys.stdout.flush()
    compared = iters - bad - skipped
    print(f"\ndone: {compared}/{iters} compared and agreed with ld64.lld"
          + (f" ({skipped} skipped: input did not build, or ld64.lld declined it)" if skipped else ""))
    if 4 * skipped > iters:
        print("FAILED: too many programs were skipped to call this a comparison")
    if keep:
        print(f"inputs preserved in {root}")
    else:
        shutil.rmtree(root, ignore_errors=True)
    return 1 if bad or 4 * skipped > iters else 0


sys.exit(main())
