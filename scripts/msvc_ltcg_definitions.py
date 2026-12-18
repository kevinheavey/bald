"""Compare common, pick-any, and strong definitions across MSVC IR and COFF."""
import os
import re
import struct


def native_comdat(path, policy, value, length=4, checksum=0):
    """One x64 COFF data COMDAT with a section auxiliary and external leader."""
    payload = struct.pack("<I", value).ljust(length, b"\0")
    section = b".data$x"
    header = struct.pack("<HHIIIHH", 0x8664, 1, 0, 60 + length, 3, 0, 0)
    contents = struct.pack("<8sIIIIIIHHI", section, 0, 0, length, 60, 0, 0, 0, 0, 0xc0301040)
    symbol = struct.pack("<8sIhHBB", section, 0, 1, 0, 3, 1)
    aux = struct.pack("<IHHIhBBh", length, 0, 0, checksum, 1, policy, 0, 0)
    leader = struct.pack("<8sIhHBB", b"chosen", 0, 1, 0, 2, 0)
    path.write_bytes(header + contents + payload + symbol + aux + leader + struct.pack("<I", 4))


def definition_links(directory, tools, driver, env, run, verify_pe, compile_units):
    sources = {
        "any1": "__declspec(selectany) volatile int chosen = 41;",
        "any2": "__declspec(selectany) volatile int chosen = 42;",
        "larger": "__declspec(selectany) volatile int chosen[2] = {48,49};",
        "nread": "extern volatile int chosen; int entry(void){return chosen;}",
        "native": "__declspec(selectany) volatile int chosen = 44;",
        "strong": "volatile int chosen = 43;",
        "other": "volatile int chosen = 45;",
        "common": "volatile int chosen;",
        "read": "extern volatile int chosen; int entry(void){return chosen;}",
        "caller": "extern volatile int chosen; int more(void); int entry(void){return chosen+more();}",
        "more": "extern volatile int chosen; int more(void){return chosen;}",
    }
    compile_units(directory, tools, env, sources, set(sources) - {"native", "more", "nread"})
    native_comdat(directory / "native8.obj", 2, 53, 8)
    native_comdat(directory / "largest.obj", 6, 51)
    native_comdat(directory / "largest8.obj", 6, 52, 8)
    native_comdat(directory / "newest.obj", 7, 61)
    native_comdat(directory / "second.obj", 7, 62)
    native_comdat(directory / "same.obj", 3, 71, checksum=7)
    native_comdat(directory / "exact.obj", 4, 72, checksum=7)
    native_comdat(directory / "exact8.obj", 4, 73, 8, checksum=7)
    native_comdat(directory / "changed.obj", 4, 72, checksum=8)
    native_comdat(directory / "large8.obj", 6, 74, 8, checksum=7)
    # LINK uses the section-definition checksum even when size and
    # contents disagree with it. Keep the first matching contribution.
    checksums = [("same large8 read", 71), ("exact exact8 read", 72), ("exact changed read", 1169)]
    cases = [
        ("any1 any2 read", 41), ("any2 any1 read", 42),
        # An earlier native LARGEST can remove the only external
        # reason to generate a pick-any. IR references still count.
        ("largest any2 read", 51), ("any2 largest read", 51),
        ("largest larger nread", 51), ("larger largest nread", 48),
        ("largest larger read", 48), ("larger largest read", 48),
        ("largest8 larger read", 52), ("larger largest8 read", 52),
        # The larger native pick-any displaces the smaller LARGEST,
        # then the generated pick-any takes precedence over it.
        ("any2 largest native8 read", 42), ("largest any2 native8 read", 42),
        ("largest native8 any2 read", 42), ("largest native8 any2 nread", 53),
        ("newest read", 61), ("common newest read", 61),
        ("newest second read", 1163), ("newest any1 read", 1169),
        ("native any2 read", 42), ("any2 native read", 42),
        ("native any2 caller more", 84), ("any1 native caller more", 82),
        ("common strong read", 43), ("strong common read", 43),
        ("common any2 read", 42), ("any1 common read", 41),
        ("strong other read", 1169), ("any1 strong read", 1169),
        ("strong any2 read", 1169), ("native strong read", 1169),
    ]
    flags = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:entry", "/incremental:no", "/opt:ref"]
    # Per-file code remains in input order, with no combined object to
    # take precedence over an earlier native pick-any definition.
    per_file = [
        ("native any2 read", 44), ("any2 native read", 42),
        ("largest any2 read", 51), ("any2 largest read", 51),
        ("largest larger nread", 48), ("larger largest nread", 51),
        ("larger largest read", 51), ("larger largest8 read", 52),
        ("any2 largest native8 read", 53), ("native any2 caller more", 88),
        ("newest read", 61), ("common newest read", 61), ("newest second read", 1163),
    ]

    def compare(label, mode, rows):
        for i, (names, result) in enumerate(rows):
            for name, cmd in [("link", [tools / "link.exe"]), ("bald", driver)]:
                out = directory / f"{name}-{label}-{i}.exe"
                args = [*cmd, mode, *flags, f"/out:{out.name}", *(s + ".obj" for s in names.split())]
                if result > 255:  # LINK diagnostic number
                    expect = (result if os.name == "nt" else result % 256) if name == "link" else 1
                    diagnostic = f"LNK{result}".encode() if name == "link" else b"chosen"
                    run(directory, args, env, expect=expect, diagnostic=diagnostic)
                    if out.exists():
                        raise RuntimeError(f"duplicate definition produced {out}")
                    continue
                run(directory, args, env)
                verify_pe(out)
                run(directory, [out], env, result)

    compare("full", "/ltcg", cases + checksums)
    compare("per-file", "/ltcg:off", per_file + checksums)
    count = len(cases) + len(per_file) + 2 * len(checksums)
    print(count, "combined and per-file COFF and IR definition cases matched LINK")
    reachability_links(directory, tools, driver, env, run, verify_pe, compile_units)


def reachability_links(directory, tools, driver, env, run, verify_pe, compile_units):
    # A static initializer takes applied's address. The disconnected pair
    # spans two objects. Adding /INCLUDE must make both functions live.
    sources = {
        "roots": """
__declspec(noinline) int applied(int x){return x+2;}
int (*volatile call)(int) = applied;
int jump(int);
__declspec(noinline) int retained(int x){return x+3;}
int entry(void){return call(19)+jump(18);}
""",
        "leaf": """
int retained(int);
__declspec(noinline) int removed(int x){return retained(x)+4;}
__declspec(noinline) int jump(int x){return x+3;}
""",
    }
    env = dict(env, VSLANG="1033")
    compile_units(directory, tools, env, sources, set(sources))
    run(directory, [tools / "lib.exe", "/nologo", "/out:roots.lib", "roots.obj", "leaf.obj"], env)
    flags = ["/nologo", "/ltcg:incremental", "/nodefaultlib", "/entry:entry",
             "/subsystem:console", "/incremental:no", "/opt:ref"]
    for name, cmd in [("roots-link", [tools / "link.exe"]), ("roots-bald", driver)]:
        for extra, expected in [([], 3), (["/include:removed"], 5), ([], 3)]:
            log = bytearray()
            exe = directory / (name + ".exe")
            run(directory, [*cmd, *flags, *extra, "/wholearchive:roots.lib", f"/out:{exe.name}"],
                env, capture=log)
            verify_pe(exe)
            run(directory, [exe], env, 42)
            match = re.search(rb"(?:All|of) (\d+) functions", log)
            if not match or int(match[1]) != expected:
                raise RuntimeError(f"{name} did not compile {expected} reachable functions: {log!r}")
    print("Callback and cross-module /INCLUDE changes under /WHOLEARCHIVE matched LINK")
