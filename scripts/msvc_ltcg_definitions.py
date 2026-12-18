"""Compare common, pick-any, and strong definitions across MSVC IR and COFF."""
import os
import re


def definition_links(directory, tools, driver, env, run, verify_pe, compile_units):
    sources = {
        "any1": "__declspec(selectany) volatile int chosen = 41;",
        "any2": "__declspec(selectany) volatile int chosen = 42;",
        "native": "__declspec(selectany) volatile int chosen = 44;",
        "strong": "volatile int chosen = 43;",
        "other": "volatile int chosen = 45;",
        "common": "volatile int chosen;",
        "read": "extern volatile int chosen; int entry(void){return chosen;}",
        "caller": "extern volatile int chosen; int more(void); int entry(void){return chosen+more();}",
        "more": "extern volatile int chosen; int more(void){return chosen;}",
    }
    compile_units(directory, tools, env, sources, set(sources) - {"native", "more"})
    cases = [
        ("any1 any2 read", 41), ("any2 any1 read", 42),
        ("native any2 read", 42), ("any2 native read", 42),
        ("native any2 caller more", 84), ("any1 native caller more", 82),
        ("common strong read", 43), ("strong common read", 43),
        ("common any2 read", 42), ("any1 common read", 41),
        ("strong other read", None), ("any1 strong read", None),
        ("strong any2 read", None), ("native strong read", None),
    ]
    flags = ["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:entry", "/incremental:no", "/opt:ref"]
    for i, (names, result) in enumerate(cases):
        for name, cmd in [("link", [tools / "link.exe", "/ltcg"]), ("bald", driver)]:
            out = directory / f"{name}-{i}.exe"
            args = [*cmd, *flags, f"/out:{out.name}", *(s + ".obj" for s in names.split())]
            if result is None:
                expect = (1169 if os.name == "nt" else 1169 % 256) if name == "link" else 1
                run(directory, args, env, expect=expect, diagnostic=b"chosen")
                if out.exists():
                    raise RuntimeError(f"duplicate definition produced {out}")
                continue
            run(directory, args, env)
            verify_pe(out)
            run(directory, [out], env, result)
    print(len(cases), "COFF and IR common, pick-any and duplicate definitions matched LINK")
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
