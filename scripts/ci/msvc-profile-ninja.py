"""Verify C2 work counters after a C++ edit using both MSVC runtimes."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from msvc_ltcg_bench import build_ninja


def run(directory, args, env, diagnostic=None):
    result = subprocess.run(args, cwd=directory, env=env, capture_output=True, timeout=180)
    log = result.stdout + result.stderr
    if result.returncode or (diagnostic and diagnostic not in log):
        raise RuntimeError(f"{args} exited {result.returncode}, expected {diagnostic!r}: {log!r}")
    return log


def check(root, bald, runtime):
    env = dict(os.environ, VSLANG="1033")
    compile_args = ["cl.exe", "/nologo", "/c", "/O2", "/GL", runtime, "/DNDEBUG"]
    ninja, compiler, _, inputs, verify = build_ninja(root, compile_args, env, run)
    driver = [bald, "--flavor", "lld-link", "/nologo", "/out:ninja.exe", "/opt:ref", "/opt:icf", *inputs]
    image = ninja / "ninja.exe"

    def link(ltcg, mode, version=b"1.12.1"):
        image.unlink(missing_ok=True)
        log = run(ninja, [*driver, ltcg, mode], env)
        verify(image, version)
        return log

    link("/ltcg", "/genprofile")
    # Full /MD profile use still fails inside C2 on this project. Exercise
    # that path with the static CRT and incremental generation with both.
    modes = ["/ltcg:incremental"]
    if runtime == "/MT":
        modes.insert(0, "/ltcg")
    for ltcg in modes:
        log = link(ltcg, "/useprofile")
        if b"profiled functions" not in log:
            raise RuntimeError(f"Ninja did not use the profile: {log!r}")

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
    if not stats or not 0 < int(stats[1]) < int(stats[2]):
        raise RuntimeError(f"expected partial Ninja recompilation: {log!r}")
    print("Ninja", runtime, "compiled", int(stats[1]), "of", int(stats[2]), "functions")
    log = link("/ltcg:incremental", "/useprofile", b"1.12.1-edited")
    if b"Bald reused the unchanged MSVC LTCG object" not in log:
        raise RuntimeError(f"expected complete Ninja object reuse: {log!r}")


if __name__ == "__main__":
    for crt in ("/MD", "/MT"):
        with tempfile.TemporaryDirectory() as directory:
            check(Path(directory), Path(sys.argv[1]).resolve(), crt)
