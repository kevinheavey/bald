"""Check Bald's lazy input translation for the explicit Microsoft LINK backend."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


def check(bald, work):
    def run(*args, expected=0):
        proc = subprocess.run(args, cwd=work, capture_output=True, timeout=90)
        if proc.returncode != expected:
            raise RuntimeError(f"{args}: {proc!r}")
        return proc.stdout + proc.stderr

    (work / "main.c").write_text("int step(void); int main(void) {return step();}")
    (work / "part.c").write_text("int step(void) {return 42;}")
    (work / "unused.c").write_text("int absent(void); int unused(void) {return absent();}")
    (work / "plugin.c").write_text("int plugin_one(void) {return 1;} int other(void) {return 2;}")
    run("cl.exe", "/nologo", "/c", "/O2", "/GL", "main.c", "part.c", "unused.c", "plugin.c")
    run("llvm-ar.exe", "rcsT", "thin.lib", "part.obj", "unused.obj", "plugin.obj")
    driver = [bald, "--flavor", "lld-link", "/ltcg", "--msvc-ltcg=" + shutil.which("link.exe"), "main.obj"]
    for value, expected_passes in [(42, 1), (42, 0), (43, 1), (43, 0)]:
        obj = f"standalone{value}"
        if not (work / (obj + ".obj")).exists():
            (work / (obj + ".c")).write_text(f"int start(void){{return {value};}}")
            run("cl.exe", "/nologo", "/c", "/GL", "/O2", "/Z7", "/Zl", "/GS-", obj + ".c")
        log = run(*driver[:-1], obj + ".obj", "/entry:start", "/subsystem:console", "/nodefaultlib",
                  "/brepro", "/time", "--cache=staged", "/out:standalone.exe")
        if f"codegen_passes={expected_passes}".encode() not in log:
            raise RuntimeError(f"unexpected LINK work count: {log[:1200]!r}")
        run(work / "standalone.exe", expected=value)
        print("Verified staged LINK passes", value, expected_passes, flush=True)
    cache = work / "staged.mslinkobj"
    if not cache.is_file():
        raise RuntimeError("missing named LINK object cache")
    # Keep the magic so repair can establish that the cache owns the
    # file. Never overwrite an unrelated file at the cache path.
    valid = cache.read_bytes()
    cache.write_bytes(b"unrelated file")
    run(*driver[:-1], "standalone43.obj", "/entry:start", "/subsystem:console", "/nodefaultlib",
        "/brepro", "/time", "--cache=staged", "/out:standalone.exe")
    if cache.read_bytes() != b"unrelated file":
        raise RuntimeError("overwrote an unrecognized file")
    cache.write_bytes(valid[:-1] + bytes([valid[-1] ^ 1]))
    for option, passes in [("staged", 1), ("staged", 0), ("0", 1), ("0", 1)]:
        log = run(*driver[:-1], "standalone43.obj", "/entry:start", "/subsystem:console", "/nodefaultlib",
                  "/brepro", "/time", "--cache=" + option, "/out:standalone.exe")
        if f"codegen_passes={passes}".encode() not in log:
            raise RuntimeError(f"unexpected LINK recovery count: {log[:1200]!r}")
        run(work / "standalone.exe", expected=43)
    for tag, inputs in (("thin", ["thin.lib"]),
                        ("group", ["/start-lib", "part.obj", "unused.obj", "plugin.obj", "/end-lib"])):
        exe = work / (tag + ".exe")
        flags = [*driver, *inputs, "/out:" + exe.name, "/includeoptional:missing", "/includeglob:plugin_*",
                 "/includeoptional:other"]
        for mode in ([], ["/genprofile"], ["/useprofile"]):
            exe.unlink(missing_ok=True)
            run(*flags, *mode)
            run(exe, expected=42)
        for root in ("/includeoptional:unused", "/includeglob:unu*"):
            result = subprocess.run([*flags, root], cwd=work, capture_output=True, timeout=90)
            if not result.returncode or b"absent" not in result.stdout + result.stderr:
                raise RuntimeError(f"did not select optional member: {result!r}")
        print("Verified LINK and PGO", tag, flush=True)
    for alias in ("thin", "group"):
        inputs = ["thin.lib"] if alias == "thin" else ["/start-lib", "part.obj", "/end-lib"]
        for mode in ("/ltcg:pgi", "/ltcg:pgo"):
            run(*driver, mode, *inputs, "/out:legacy-" + alias + ".exe")
            run(work / ("legacy-" + alias + ".exe"), expected=42)
    folder = work / "libraries"
    folder.mkdir()
    run("llvm-ar.exe", "rcsT", "libraries/test.lib", "part.obj", "plugin.obj")
    for i, options in enumerate([["/libpath:libraries", "test.lib", "/includeglob:plugin_*"],
                                 ["/wholearchive:libraries/test.lib"],
                                 ["/wholearchive", "libraries/test.lib"]]):
        exe = work / f"search{i}.exe"
        for mode in ("/genprofile", "/useprofile"):
            run(*driver, *options, "/out:" + exe.name, mode)
            run(exe, expected=42)
    prior = os.environ["LIB"]
    os.environ["LIB"] = str(folder) + ";" + prior
    try:
        for mode in ("/genprofile", "/useprofile"):
            run(*driver, "test.lib", "/includeglob:plugin_*", "/out:lib.exe", mode)
            run(work / "lib.exe", expected=42)
    finally:
        os.environ["LIB"] = prior
    # Make the expanded command exceed CreateProcessW's limit.
    (work / "long.rsp").write_text('"/libpath:library path with spaces/"\n' * 1400 + 'part.obj "/out:large file.exe"')
    for mode in ("/genprofile", "/useprofile"):
        run(*driver, "@long.rsp", mode)
        run(work / "large file.exe", expected=42)
    run("cl.exe", "/nologo", "/c", "/O2", "part.c", "plugin.c")
    run("llvm-ar.exe", "rcsT", "indexed.lib", "part.obj", "plugin.obj")
    (work / "chain.c").write_text("int more(void); int step(void) {return more() + 1;}")
    (work / "leaf.c").write_text("int more(void) {return 41;}")
    run("cl.exe", "/nologo", "/c", "/O2", "chain.c", "leaf.c")
    run("llvm-ar.exe", "rcsT", "chain.lib", "chain.obj", "plugin.obj", "leaf.obj")
    # Pass the former four-round cutoff. The remaining object is readable
    # and has a real body, so eager packaging cannot pass via an I/O error.
    for i in range(6):
        name = "step" if i == 0 else f"step{i}"
        body = (f"int step{i+1}(void); int {name}(void){{ return step{i+1}()+1; }}"
                if i < 5 else f"int {name}(void){{return 37;}}")
        (work / f"deep{i}.c").write_text(body)
    run("cl.exe", "/nologo", "/c", "/O2", "/Zl", *(f"deep{i}.c" for i in range(6)))
    run("llvm-ar.exe", "rcsT", "deep.lib", *(f"deep{i}.obj" for i in range(6)), "leaf.obj")
    # One dependency points back at the first member. A second archive
    # has two providers for the same symbol; LINK must pick the first.
    (work / "cycle.c").write_text("int more(void); int base(void){return 41;} int step(void){return more()+1;}")
    (work / "back.c").write_text("int base(void); int more(void){return base();}")
    (work / "other.c").write_text("int more(void){return 0;}")
    run("cl.exe", "/nologo", "/c", "/O2", "/Zl", "cycle.c", "back.c", "other.c")
    run("llvm-ar.exe", "rcsT", "cycle.lib", "cycle.obj", "back.obj", "plugin.obj")
    run("llvm-ar.exe", "rcsT", "ambiguous.lib", "cycle.obj", "back.obj", "other.obj")
    for library in ("cycle", "ambiguous"):
        log = run(*driver, library + ".lib", "/time", "/out:" + library + ".exe")
        if b"member_copies=2 " not in log or b"skipped_members=1" not in log:
            raise RuntimeError(f"eager archive expansion in {library}: {log[:800]!r}")
        run(work / (library + ".exe"), expected=42)
    # An existing but unreadable member proves that lookup does not open
    # unused bodies. A directory is deliberately present at its pathname.
    (work / "plugin.obj").unlink()
    (work / "plugin.obj").mkdir()
    for mode in ([], ["/genprofile"], ["/useprofile"]):
        log = run(*driver, "indexed.lib", "/time", "/out:lazy.exe", *mode)
        if b"skipped_members=1" not in log or b"member_copies=1 " not in log:
            raise RuntimeError(f"expected one selected member: {log[:800]!r}")
        run(work / "lazy.exe", expected=42)
        print("Verified lazy archive", mode, [l for l in log.splitlines() if b"skipped_members=" in l], flush=True)
        log = run(*driver, "chain.lib", "/time", "/out:chain.exe", *mode)
        if b"skipped_members=1" not in log or b"member_copies=2 " not in log:
            raise RuntimeError(f"expected two selected members: {log[:800]!r}")
        run(work / "chain.exe", expected=42)
        log = run(*driver, "deep.lib", "/time", "/out:deep.exe", *mode)
        if any(v not in log for v in (b"skipped_members=1", b"member_copies=6 ", b"selection_passes=1 ")):
            raise RuntimeError(f"expected six extractions in one probe: {log[:800]!r}")
        run(work / "deep.exe", expected=42)
        print("Verified deep archive", mode, [l for l in log.splitlines() if b"skipped_members=" in l], flush=True)
    (work / "plugin.obj").rmdir()
    for mode in ([], ["/genprofile"], ["/useprofile"]):
        run(*driver, "indexed.lib", "/out:indexed.exe", *mode)
        run(work / "indexed.exe", expected=42)
    for root in ("/include:plugin_one", "/wholearchive"):
        if not subprocess.run([*driver, "indexed.lib", root, "/out:missing.exe"], cwd=work).returncode:
            raise RuntimeError("accepted absent indexed member")
    print("Verified whole, search paths, long command and indexed thin inputs", flush=True)
    run("lib.exe", "/nologo", "/out:libraries/defaults.lib", "part.obj", "unused.obj")
    for mode in ([], ["/genprofile"]):
        result = subprocess.run([*driver, "/libpath:libraries", "/defaultlib:defaults", "/out:defaults.exe",
                                 "/includeoptional:unused", *mode], cwd=work, capture_output=True, timeout=90)
        if not result.returncode or b"absent" not in result.stdout + result.stderr:
            raise RuntimeError(f"optional default library was not selected: {result!r}")
    (work / "main.c").write_text('#pragma comment(lib,"defaults")\nint step(void); int main(void){return step();}')
    run("cl.exe", "/nologo", "/c", "/O2", "/GL", "main.c")
    for mode in ([], ["/genprofile"]):
        result = subprocess.run([*driver, "/libpath:libraries", "/out:transitive.exe",
                                 "/includeoptional:unused", *mode], cwd=work, capture_output=True, timeout=90)
        if not result.returncode or b"absent" not in result.stdout + result.stderr:
            raise RuntimeError(f"transitive root was not selected: {result!r}")
    # The first optional member itself requests another default library.
    (work / "plugin.c").write_text('#pragma comment(lib,"later")\n__declspec(dllexport) int first_plugin(void){return 1;}')
    (work / "later.c").write_text('__declspec(dllexport) int next_plugin(void){return 2;}')
    run("cl.exe", "/nologo", "/c", "/O2", "/GL", "plugin.c", "later.c")
    run("lib.exe", "/nologo", "/out:libraries/defaults.lib", "part.obj", "plugin.obj")
    run("lib.exe", "/nologo", "/out:libraries/later.lib", "later.obj")
    for label, roots in [("exact", ["/includeoptional:first_plugin", "/includeoptional:next_plugin"]),
                         ("glob", ["/includeglob:*_plugin"]), ("suppressed", ["/nodefaultlib:later", "/includeglob:*_plugin"])]:
        exe = work / (label + ".exe")
        for mode in ([], ["/genprofile"], ["/useprofile"]):
            log = run(*driver, "/libpath:libraries", "/out:" + exe.name, "/time", *roots, *mode)
            if not mode and b"codegen_passes=1" not in log:
                raise RuntimeError(f"repeated staged LINK code generation: {log[:700]!r}")
            if label == "exact" and b"selection_passes=2 " not in log:
                raise RuntimeError(f"redundant discovery of known roots: {log[:700]!r}")
            run(exe, expected=42)
            exports = run("dumpbin.exe", "/exports", exe)
            if b"first_plugin" not in exports or (b"next_plugin" in exports) != (label != "suppressed"):
                raise RuntimeError(f"incorrect default-library roots {exports[-900:]!r} {log[:600]!r}")
            print(label, mode, [line for line in log.splitlines() if b"selection_passes=" in line], flush=True)
    print("Verified explicit and transitive default libraries", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
