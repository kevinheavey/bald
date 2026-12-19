"""Check compiled PE providers and clients across fresh links and actual edits."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import tempfile

import validator_adler as adler


EXPORTS = ("adler32", "adler32_z", "revision")
DLL = ["--dll", "checks.dll", *[arg for name in EXPORTS for arg in ("--export", name)]]
EXE = ["--entry", "start", "--provider", "checks.dll",
       *[arg for name in EXPORTS for arg in ("--import", name)]]
SMALL = """
unsigned adler32(unsigned s, const unsigned char *p, unsigned n) { return s + n + p[0]; }
unsigned adler32_z(unsigned s, const unsigned char *p, unsigned long long n) { return s + n + p[0]; }
"""
TLS = """
#pragma section(".tls",read,write)
#pragma section(".tls$ZZZ",read,write)
__declspec(allocate(".tls")) char tls_start[4] = { 42 };
__declspec(allocate(".tls$ZZZ")) char tls_end = 0;
unsigned _tls_index;
extern volatile unsigned attached;
static void init(void *a, unsigned reason, void *b) {
    if (reason == 1) attached = 1;
}
void (*const callbacks[])(void *,unsigned,void *) = {init,0};
const struct { const void* x[4]; unsigned a,b; } _tls_used =
    { {tls_start, &tls_end, &_tls_index, callbacks},0,0 };
"""


def sources(seed, revision, swap, real):
    payload = adler.PAYLOAD if real else b"small"
    lengths = adler.LENGTHS if real else (1, 5)
    expected = adler.checksums(seed) if real else [seed+n+payload[0] for n in lengths]
    calls = []
    for n, checksum in zip(lengths, expected, strict=True):
        funcs = EXPORTS[:2][::-1] if swap else EXPORTS[:2]
        for func, addr in zip(funcs, ("pointer", "msg+1"), strict=True):
            calls.append(f"if ({func}(seed,{addr},{n}) != {checksum}u) return 2;")
    return {
        "version": f"unsigned revision(void) {{ return {revision}; }}",
        "main": f"""
            __declspec(dllimport) unsigned adler32(unsigned, const unsigned char*, unsigned);
            __declspec(dllimport) unsigned adler32_z(unsigned, const unsigned char*, unsigned long long);
            __declspec(dllimport) unsigned revision(void);
            extern unsigned char msg[];
            extern unsigned seed;
            extern volatile unsigned attached;
            unsigned char *volatile pointer = msg+1;
            int start(void) {{
                if (attached != 1 || revision() != {revision}) return 1;
                {' '.join(calls)}
                return 0;
            }}""",
        "data": f"""
            unsigned char msg[]={{42, {','.join(map(str,payload))}}};
            __declspec(selectany) unsigned seed = {seed};
            volatile unsigned attached = 2;""",
        "other": "__declspec(selectany) unsigned seed = 99;",
    }


def run(command, work, **kw):
    result = subprocess.run(command, cwd=work, timeout=90, capture_output=True, text=True, **kw)
    if result.returncode:
        raise ValueError((command, result.returncode, result.stdout, result.stderr))
    return result.stdout + result.stderr


def compile_c(work, name, source, debug=False):
    path = work / (name + ".c")
    if path.exists() and path.read_text() == source:
        return
    path.write_text(source)
    run(["clang", "-target", "x86_64-pc-windows-msvc", "-ffreestanding", "-O2", "-fno-builtin",
         "-funwind-tables", *(["-g", "-gcodeview"] if debug else []), *(["-ffunction-sections"] if name == "main" else []), "-fno-stack-protector", "-DZ_SOLO", "-c", path.name, "-o", name+".obj"], work)


def reject(work, command, reason):
    result = subprocess.run(command, cwd=work, timeout=20, text=True, capture_output=True)
    if result.returncode != 1 or reason not in result.stderr or "panicked" in result.stderr:
        raise ValueError(("expected rejection", reason, command, result))


class Pe:
    """Locate mutation sites without using the validator or Bald."""
    def __init__(self, raw):
        self.raw = raw
        self.p = self.u32(60) + 24
        self.sections = {}
        for i in range(struct.unpack_from("<H", raw, self.p-18)[0]):
            header = self.p+240+i*40
            name, size, rva, _, offset = struct.unpack_from("<8s4I", raw, header)
            self.sections[name.rstrip(b"\0")] = (rva, offset, size, header)

    def u32(self, at):
        return struct.unpack_from("<I", self.raw, at)[0]

    def offset(self, rva):
        for start, pos, size, _ in self.sections.values():
            if start <= rva < start+size:
                return pos + rva-start
        raise ValueError(rva)

    def directory(self, number):
        return self.u32(self.p+112+8*number)

    def mutations(self, dll):
        if dll:
            directory = self.offset(self.directory(0))
            address = self.offset(self.u32(directory+28))
            yield address, self.raw[address+4:address+8], "export target"
            yield self.offset(self.u32(directory+36)), b"\x01", "export target"
            yield self.offset(self.u32(directory+12)), b"X", "export DLL name"
            return
        text, pos, size, header = self.sections[b".text"]
        iat = self.directory(12)
        # Redirect an actual indirect call to a *different valid* import.
        # Both functions implement the same checksum for all these lengths.
        for i in range(pos, pos+size-5):
            if self.raw[i:i+2] == b"\xff\x15":
                pc = text+i-pos+6
                if pc+self.u32(i+2) == iat:
                    yield i+2, struct.pack("<I", iat+8-pc), '__imp_adler32"'
                    break
        else:
            raise ValueError("no call to the first IAT slot")
        thunk = self.raw.index(b"\xff\x25", pos, pos+size)
        yield thunk+2, struct.pack("<I", self.u32(thunk+2)+8), "thunk target"
        yield self.p+16, struct.pack("<I", text+1), "entry point"
        yield header+39, b"\xe0", "permissions"
        yield pos, bytes([self.raw[pos] ^ 1]), "literal bytes"
        yield self.offset(self.u32(self.offset(iat))), b"\x01", "import hint"
        # Swap both tables, so comparing ILT to IAT alone would pass.
        lookup = self.offset(self.u32(self.offset(self.directory(1))))
        both = bytearray(self.raw[lookup:self.offset(iat)+16])
        both[0:8], both[8:16] = both[8:16], both[0:8]
        both[-16:-8], both[-8:] = both[-8:], both[-16:-8]
        yield lookup, both, "expected string"
        yield self.offset(iat), self.raw[self.offset(iat)+8:self.offset(iat)+16], "IAT and lookup"
        descriptor = self.offset(self.directory(1))
        yield self.offset(self.u32(descriptor+12)), b"X", "expected string"
        yield self.offset(self.u32(self.offset(iat)))+2, b"X", "expected string"
        yield descriptor+20, b"X", "unterminated imports"
        yield self.offset(self.directory(3))+8, b"\x01", "relocation"
        yield self.p+116+8*3, b"\x18", "exception directory"
        yield self.offset(self.directory(5))+8, b"\x02", "DIR64"
        data = self.sections[b".data"][1]
        yield data, bytes([self.raw[data] ^ 1]), "relocation"
        yield self.p+116+8*9, b"\x20", "TLS directory"
        yield self.offset(self.directory(9))+24, b"\x01", "relocation"


def controls(work, check, raw, dll):
    count = 0
    for offset, change, reason in Pe(raw).mutations(dll):
        bad = bytearray(raw)
        bad[offset:offset+len(change)] = change
        (work/"bad").write_bytes(bad)
        reject(work, [check[0], "bad", *check[2:]], reason)
        count += 1
    if dll:
        return count
    lib = (work/"checks.lib").read_bytes()
    # Change both sides of the binding. The independently specified DLL
    # identity must still rule this out, even with coherent archive indexes.
    (work/"bad").write_bytes(raw.replace(b"checks.dll", b"others.dll"))
    (work/"bad.lib").write_bytes(lib.replace(b"checks.dll", b"others.dll"))
    reject(work, [check[0], "bad", "--implib", "bad.lib", *check[4:]], "archive member")
    first = 68
    second = first + int(lib[56:66])
    second += second%2 + 60
    indices = second + 8 + 4*struct.unpack_from("<I", lib, second)[0]
    for offset, reason in [
        (first+7, "first linker member binding"),
        (indices, "second linker member binding"),
        (lib.rindex(b"checks.dll"), "import library binding"),
    ]:
        bad = bytearray(lib)
        bad[offset] ^= 1
        (work/"bad.lib").write_bytes(bad)
        reject(work, [*check[:3], "bad.lib", *check[4:]], reason)
    # The discarded COMDAT has the same symbol but a different value.
    backwards = list(check)
    i = backwards.index("data.obj")
    backwards[i:i+2] = ["other.obj", "data.obj"]
    reject(work, backwards, "literal bytes")
    return count + 5


def pdb_pages(raw):
    """Find the start of each MSF stream in the small fixture PDB."""
    def get(at):
        return struct.unpack_from("<I", raw, at)[0]

    block = get(32)
    if get(44) > block:
        raise ValueError("expected one directory page in the fixture")
    directory = get(get(52) * block) * block
    count = get(directory)
    at = directory + 4 + count*4
    pages = []
    for i in range(count):
        size = get(directory + 4 + i*4)
        if size in (0xffffffff, 0):
            pages.append(None)
            continue
        pages.append(get(at) * block)
        at += 4*((size+block-1)//block)
    return pages


def pdb_controls(work, check, raw, previous):
    # Give the controls their own same-length path. Touching the published
    # PDB would invalidate the linker's side-output identity for the next edit.
    path = work/"bad.pdb"
    image = (work/"app.exe").read_bytes()
    pe = Pe(image)
    rsds = pe.offset(pe.u32(pe.offset(pe.directory(6)) + 20))
    filename = image.index(b"app.pdb\0", rsds+24)
    (work/"bad.exe").write_bytes(image[:filename]+b"bad.pdb"+image[filename+7:])
    check = ["bad.pdb" if arg == "app.pdb" else arg for arg in check]
    check[1] = "bad.exe"
    path.write_bytes(raw)
    run(check, work)
    pages = pdb_pages(raw)
    info, dbi = pages[1], pages[3]

    def get(at):
        return struct.unpack_from("<I", raw, at)[0]

    first = dbi + 64 + get(dbi+24)
    section_map = first + get(dbi+28)
    debug = section_map + sum(get(dbi+i) for i in (32, 36, 40, 52))
    if debug+12 > dbi+4096:
        raise ValueError("expected DBI headers on one page")
    sections = pages[struct.unpack_from("<H", raw, debug+10)[0]]
    live = next(p for p in range(first+4, section_map, 28) if get(p+8))
    count = 0
    if previous is None:
        for offset, reason in [
            (info+12, "PDB GUID or age"),
            (info+8, "PDB GUID or age"),
            (dbi+8, "DBI header or age"),
            (dbi+128, "PDB module"),
            (live+4, "PDB contribution"),
            (live+16, "PDB contribution"),
            (live+20, "PDB contribution"),
            (section_map+4+16, "DBI section map"),
            (sections+12, "PDB section headers"),
        ]:
            bad = bytearray(raw)
            bad[offset] ^= 1
            path.write_bytes(bad)
            reject(work, check, reason)
            count += 1
        path.write_bytes(raw[:-1])
        reject(work, check, "MSF extent")
        count += 1
    else:
        # Preserve the new identity on an older, same-layout side file.
        # Section attribution must still distinguish the original bytes.
        old = bytearray(previous)
        _, old_info, _, old_dbi = pdb_pages(old)[:4]
        old[old_info+8:old_info+28] = raw[info+8:info+28]
        old[old_dbi+8:old_dbi+12] = raw[dbi+8:dbi+12]
        path.write_bytes(old)
        reject(work, check, "PDB contribution owner, range or CRC")
        count += 1
    return count


def campaign(args, work):
    incremental = work.name == "incremental"
    linker = "lld-link"
    if work.name != "lld":
        (work/"lld-link").symlink_to(args.linker)
        linker = "./lld-link"
    if args.zlib:
        adler.prepare(args.zlib, work/"z")
        for header in ("zlib.h", "zconf.h", "zutil.h"):
            (work/header).symlink_to(work/"z"/header)
        compile_c(work, "adler", (work/"z/adler32.c").read_text())
    else:
        compile_c(work, "adler", SMALL)
    compile_c(work, "tls", TLS, args.debug)
    options = [linker, "/machine:x64", "/nodefaultlib", "/subsystem:console", "/fixed:no",
               "/dynamicbase", "/opt:noref,noicf"]
    options += ["/incremental", "--stats", "--no-fork"] if incremental else ["/incremental:no"]
    client = ["main.obj", "data.obj", "other.obj", "tls.obj"]
    provider = ["adler.obj", "version.obj"]
    links = [
        ("checks.dll", DLL, provider, ["/dll", "/noentry", "/implib:checks.lib",
                                     *["/export:"+s for s in EXPORTS], *provider]),
        ("app.exe", EXE, client, ["/entry:start", *(["/debug", "/pdb:app.pdb"] if args.debug else []), *client, "checks.lib"]),
    ]
    totals = Counter()
    previous = {}
    for stage, (seed, version, swapped) in enumerate([
        (19, 7, False), (19, 7, True), (23, 9, True), (19, 7, False), (19, 7, False)
    ]):
        for name, source in sources(seed, version, swapped, args.zlib).items():
            compile_c(work, name, source, args.debug and name != "version")
        for filename, spec, objects, args_link in links:
            dll = filename == "checks.dll"
            check = [args.validator, filename, "--implib", "checks.lib", *spec, *objects]
            if args.debug and not dll:
                check.extend(["--pdb", "app.pdb"])
            if incremental:
                check.append("--incremental")
            changed = stage in ((2, 3) if dll else (1, 2, 3))
            if changed:
                reject(work, check, "relocation" if stage == 1 else "literal bytes")
                totals["stale"] += 1
            log = run([*options, "/out:"+filename, *args_link], work)
            if incremental and stage:
                route = "patch-link" if changed else "null-link"
                if f"{route}:" not in log:
                    raise ValueError((filename, stage, route, log))
                totals[route] += 1
            raw = (work/filename).read_bytes()
            report = run(check, work)
            if not dll and not all(field in report.split() for field in (
                "discarded=1", "unwind=1", "tls=1", "dir64=6", f"pdb={int(args.debug)}",
            )):
                raise ValueError(report)
            if not stage:
                print(work.name, report.strip(), flush=True)
                totals["mutations"] += controls(work, check, raw, dll)
            if args.debug and not dll:
                pdb = (work/"app.pdb").read_bytes()
                if stage in (0, 2, 3):
                    totals["pdb_controls"] += pdb_controls(work, check, pdb, previous.get("app.pdb"))
                if stage == 4 and incremental and pdb != previous["app.pdb"]:
                    raise ValueError("no-op rewrote PDB bytes")
                previous["app.pdb"] = pdb
                totals["pdb"] += 1
            if stage == 4 and incremental and raw != previous[filename]:
                raise ValueError("no-op rewrote image bytes")
            previous[filename] = raw
            totals["accepted"] += 1
        if args.wine:
            # The Wine server can outlive this EXE and inherit its pipes.
            # Wait for the client process, without waiting for server EOF.
            subprocess.run([args.wine, "app.exe"], cwd=work, check=True, timeout=90,
                           env=dict(os.environ, WINEDEBUG="-all"))
            totals["executed"] += 1
    print(work.name, dict(totals), flush=True)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--zlib", type=Path)
    parser.add_argument("--wine")
    parser.add_argument("--debug", action="store_true", help="build CodeView objects and validate EXE PDBs")
    parser.add_argument("--jobs", type=int, default=min(3, os.cpu_count() or 3),
                        help="campaigns to run concurrently")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.linker = args.linker.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    totals = Counter()
    names = ("lld", "fresh", "incremental")
    with tempfile.TemporaryDirectory() as directory:
        works = []
        for name in names:
            work = Path(directory)/name
            work.mkdir()
            works.append(work)
        workers = min(args.jobs, len(works))
        if workers <= 1:
            for work in works:
                totals.update(campaign(args, work))
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                for result in pool.map(lambda work: campaign(args, work), works):
                    totals.update(result)
    expected = Counter(accepted=30, mutations=75, stale=15)
    expected.update({"patch-link": 5, "null-link": 3})
    if args.wine:
        expected["executed"] = 15
    if args.debug:
        expected.update(pdb=15, pdb_controls=36)
    if totals != expected:
        raise ValueError((totals, expected))
    print("PE x64", dict(totals))


if __name__ == "__main__":
    main()
