"""Verify C2 work counters after a C++ edit using both MSVC runtimes."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from msvc_profile_tools import environments

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from msvc_ltcg_bench import build_ninja


def run(directory, args, env, diagnostic=None):
    result = subprocess.run(args, cwd=directory, env=env, capture_output=True, timeout=180)
    log = result.stdout + result.stderr
    if result.returncode or (diagnostic and diagnostic not in log):
        raise RuntimeError(f"{args} exited {result.returncode}, expected {diagnostic!r}: {log!r}")
    return log


def check(root, bald, tools, runtime, env, debug=None):
    env = dict(env, VSLANG="1033", BALD_INTERNAL_USER_CACHE=str(root / "cache"))
    env.pop("BALD_CACHE", None)
    # Windows resolves a bare executable using the parent process's PATH.
    compile_args = [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", runtime, "/DNDEBUG"]
    if debug:
        compile_args.extend(["/Zi", "/Fdshared.pdb"])
    ninja, compiler, _, inputs, verify = build_ninja(root, compile_args, env, run)
    if debug == "split":
        compiler = ["/Fdsecond.pdb" if arg == "/Fdshared.pdb" else arg for arg in compiler]
        run(ninja, [*compiler, "src/ninja.cc"], env)
    driver = [bald, "--flavor", "lld-link", "/nologo", "/out:ninja.exe", "/opt:ref", "/opt:icf", *inputs]
    if debug:
        driver.append("/debug")
    image = ninja / "ninja.exe"

    def link(ltcg, mode, version=b"1.12.1"):
        image.unlink(missing_ok=True)
        log = run(ninja, [*driver, ltcg, mode, "/time"], env)
        verify(image, version)
        return log

    link("/ltcg", "/genprofile")
    # Exercise LINK on a real C++ training database before Bald uses it.
    pgd = ninja / "ninja.pgd"
    original_pgd = pgd.read_bytes()
    image.unlink()
    report = run(ninja, [tools / "link.exe", *driver[3:], "/ltcg", "/useprofile"], env)
    if b"profiled functions" not in report:
        raise RuntimeError(f"LINK did not apply the Ninja profile: {report!r}")
    verify(image)
    pgd.write_bytes(original_pgd)
    reused = b"Bald reused the unchanged MSVC LTCG object"
    for ltcg in ("/ltcg", "/ltcg:incremental"):
        log = link(ltcg, "/useprofile")
        if b"profiled functions" not in log:
            raise RuntimeError(f"Ninja did not use the profile: {log!r}")
        # Both warm links must bypass C2 startup and staging the incremental pair.
        for _ in range(2):
            log = link(ltcg, "/useprofile")
            if reused not in log or b"pe-c2-replay:" not in log or b"pe-c2-stage:" in log:
                raise RuntimeError(f"expected complete Ninja object reuse for {ltcg}: {log!r}")

    source = ninja / "src/ninja.cc"
    original = rb'printf("%s\n", kNinjaVersion);'
    code = source.read_bytes()
    if code.count(original) != 1:
        raise RuntimeError("Missing Ninja version handler")
    # Add a second call so even the machine code must change.
    source.write_bytes(code.replace(original, b'{ printf("%s", kNinjaVersion); puts("-edited"); }'))
    run(ninja, [*compiler, "src/ninja.cc"], env)
    log = link("/ltcg:incremental", "/useprofile", b"1.12.1-edited")
    stats = re.search(rb"(\d+) of (\d+) functions [^\n]*were compiled", log)
    if not stats or not 0 < int(stats[1]) <= max(8, int(stats[2]) // 100):
        raise RuntimeError(f"expected partial Ninja recompilation: {log!r}")
    print("Ninja", runtime, "compiled", int(stats[1]), "of", int(stats[2]), "functions")
    if debug:
        details = run(ninja, ["llvm-pdbutil.exe", "dump", "-modules", "-l", "ninja.pdb"], env)
        details = details.lower()
        if b"ninja.cc" not in details or b"ninja.iobj" not in details:
            raise RuntimeError("missing Ninja source lines or module")
        import time
        time.sleep(2.1)  # Wait for the filesystem timestamp guard.
        link("/ltcg:incremental", "/useprofile", b"1.12.1-edited")
    log = link("/ltcg:incremental", "/useprofile", b"1.12.1-edited")
    if debug and (b"pdb_read=0 " not in log or b"pe-c2-debug-replay:" not in log
                  or b"ipdb_buffered=0 " not in log or b"generation_requests=0" not in log):
        raise RuntimeError(f"expected PDB and IPDB reuse: {log!r}")
    if reused not in log or b"pe-c2-replay:" not in log or b"pe-c2-stage:" in log:
        raise RuntimeError(f"expected complete Ninja object reuse: {log!r}")


if __name__ == "__main__":
    bald = Path(sys.argv[1]).resolve()
    for root, arch, tools, env in environments():
        if "--debug" in sys.argv:
            if arch == "x64" and root.name.startswith("14.44."):
                for debug in ["shared", "split"]:
                    print("Ninja /Zi", debug, flush=True)
                    with tempfile.TemporaryDirectory() as directory:
                        check(Path(directory), bald, tools, "/MD", env, debug)
            continue
        if arch != "x64" and not root.name.startswith("14.44."):
            continue
        print("Testing Ninja with MSVC", root.name, arch, flush=True)
        for crt in ("/MD", "/MT"):
            with tempfile.TemporaryDirectory() as directory:
                if arch == "x86":
                    import shutil
                    shutil.copy(root / "bin/Hostx86/x86/pgort140.dll", directory)
                    env["PATH"] = directory + ";" + env["PATH"]
                check(Path(directory), bald, tools, crt, env)
