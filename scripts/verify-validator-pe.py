"""Check compiled PE providers and clients across fresh links and actual edits."""

import argparse
from collections import Counter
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


def compile_c(work, name, source):
    path = work / (name + ".c")
    if path.exists() and path.read_text() == source:
        return
    path.write_text(source)
    run(["clang", "-target", "x86_64-pc-windows-msvc", "-ffreestanding", "-O2", "-fno-builtin",
         "-funwind-tables", *(["-ffunction-sections"] if name == "main" else []), "-fno-stack-protector", "-DZ_SOLO", "-c", path.name, "-o", name+".obj"], work)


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
    compile_c(work, "tls", TLS)
    options = [linker, "/machine:x64", "/nodefaultlib", "/subsystem:console", "/fixed:no",
               "/dynamicbase", "/opt:noref,noicf"]
    options += ["/incremental", "--stats", "--no-fork"] if incremental else ["/incremental:no"]
    client = ["main.obj", "data.obj", "other.obj", "tls.obj"]
    provider = ["adler.obj", "version.obj"]
    links = [
        ("checks.dll", DLL, provider, ["/dll", "/noentry", "/implib:checks.lib",
                                     *["/export:"+s for s in EXPORTS], *provider]),
        ("app.exe", EXE, client, ["/entry:start", *client, "checks.lib"]),
    ]
    totals = Counter()
    previous = {}
    for stage, (seed, version, swapped) in enumerate([
        (19, 7, False), (19, 7, True), (23, 9, True), (19, 7, False), (19, 7, False)
    ]):
        for name, source in sources(seed, version, swapped, args.zlib).items():
            compile_c(work, name, source)
        for filename, spec, objects, args_link in links:
            dll = filename == "checks.dll"
            check = [args.validator, filename, "--implib", "checks.lib", *spec, *objects]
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
            if not dll and ("discarded=1 " not in report or "unwind=1 " not in report):
                raise ValueError(report)
            if not stage:
                print(work.name, report.strip(), flush=True)
                totals["mutations"] += controls(work, check, raw, dll)
            if stage == 4 and incremental and raw != previous[filename]:
                raise ValueError("no-op rewrote image bytes")
            previous[filename] = raw
            totals["accepted"] += 1
        if args.wine:
            run([args.wine, "app.exe"], work, env=dict(os.environ, WINEDEBUG="-all"))
            totals["executed"] += 1
    print(work.name, dict(totals), flush=True)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--zlib", type=Path)
    parser.add_argument("--wine")
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    totals = Counter()
    with tempfile.TemporaryDirectory() as directory:
        for name in ("lld", "fresh", "incremental"):
            work = Path(directory)/name
            work.mkdir()
            totals.update(campaign(args, work))
    print("PE x64", dict(totals))


if __name__ == "__main__":
    main()
