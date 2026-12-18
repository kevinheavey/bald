"""Compare common, pick-any, and strong definitions across MSVC IR and COFF."""
import os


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
