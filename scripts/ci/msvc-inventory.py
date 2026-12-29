"""Exercise explicit BC26 helpers, profile state and native/C2 reuse with real cl and LINK."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
from msvc_profile_tools import environments


def check(bald, root, arch, tools, env, work):
    env = dict(env, BALD_INTERNAL_USER_CACHE=str(work / "cache"), VSLANG="1033")
    env.pop("BALD_CACHE", None)
    if arch == "x86":
        shutil.copy(root / "bin/Hostx86/x86/pgort140.dll", work)

    def run(*args, expected=0, fail=False):
        proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=90)
        if (not proc.returncode if fail else proc.returncode != expected):
            raise RuntimeError(f"{args}: {proc!r}")
        return proc.stdout + proc.stderr

    def compile_unit(name, body):
        (work / f"{name}.c").write_text(body)
        run(tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Z7", name + ".c")

    compile_unit("main", "int add(int); int main(int n, char **v) { return add(n); }")
    compile_unit("part", "int add(int x) {return x+40;}")
    image = work / "test.exe"
    driver = [bald, "--flavor", "lld-link", "/time", "/out:test.exe", "main.obj", "part.obj"]
    for expected in [2, 0, 1]:
        if expected == 1:
            compile_unit("part", "int add(int x) {return x+41;}")
        log = run(*driver, "/ltcg:off")
        if f"converted={expected} ".encode() not in log:
            raise RuntimeError(f"unexpected conversions {log!r}")
        run(image, expected=42 if expected == 1 else 41)
    print("Verified 2,0,1 per-file compilations", arch, flush=True)

    proof = [*driver, "/ltcg", "/brepro", "--cache=proof"]
    for mode in ([], ["/debug", "/map:test.map", "/pdb:test.pdb"]):
        first = run(*proof, *mode)
        print("Image", mode, [v for v in first.splitlines() if b"pe-c2-image" in v], flush=True)
        log = run(*proof, *mode)
        if b"pe-c2-image-replay:" not in log or b"pe-link:" in log or b"native_links=0 image_writes=0" not in log:
            raise RuntimeError(f"expected image reuse: {log!r}")
        run(image, expected=42)
        victim = work / "test.map" if mode else image
        victim.write_bytes(b"damaged")
        if b"pe-c2-image-replay:" in run(*proof, *mode) or victim.read_bytes() == b"damaged":
            raise RuntimeError("failed to repair damaged output")
        victim.unlink()
        if b"pe-c2-image-replay:" in run(*proof, *mode) or not victim.exists():
            raise RuntimeError("failed to replace absent output")
        if mode:
            pdb = work / "test.pdb"
            pdb.unlink()
            if b"pe-c2-image-replay:" in run(*proof, *mode) or not pdb.is_file():
                raise RuntimeError("failed to recover a missing PDB")
    for value in [7, 8]:
        (work / "native.c").write_text(f"int external = {value};")
        run(tools / "cl.exe", "/nologo", "/c", "native.c")
        if b"pe-c2-image-replay:" in run(*proof, "native.obj"):
            raise RuntimeError("replayed after changing a native object")
    for extra in (["/opt:noicf"], ["/nodefaultlib:never.lib"]):
        if b"pe-c2-image-replay:" in run(*proof, *extra):
            raise RuntimeError("reused different command")
    for _ in range(2):
        if b"pe-c2-image-replay:" in run(*driver, "/ltcg", "/brepro", "--cache=0"):
            raise RuntimeError("ignored --cache=0")
    print("Verified deterministic image and side outputs", arch, flush=True)

    helper = work / "current.exe"
    shutil.copy(bald.with_name("bald-c2.exe"), helper)
    explicit = [*driver[:-1], "/start-lib", "part.obj", "/end-lib",
                "--msvc-c2-bc26=" + str(helper), "--cache=worker"]
    cold = run(*explicit[:-1], "/ltcg", "--cache=0")
    if b"pe-c2-helper:" not in cold or b"pe-c2-replay:" in cold:
        raise RuntimeError(f"explicit helper was bypassed: {cold!r}")
    for mode in ("/ltcg", "/ltcg:incremental"):
        for _ in range(2):
            log = run(*explicit, mode)
            run(image, expected=42)
        if b"pe-c2-replay:" not in log:
            raise RuntimeError(f"missing explicit replay: {log!r}")
    run(*explicit, "/ltcg", "/genprofile")
    run(image, expected=42)
    for mode in ("/ltcg", "/ltcg:incremental"):
        for _ in range(2):
            log = run(*explicit, mode, "/useprofile")
            run(image, "cold", expected=43)
        if b"pe-c2-replay:" not in log:
            raise RuntimeError(f"missing explicit profile replay: {log!r}")
    with helper.open("ab") as stream:
        stream.write(b"changed")
    if b"pe-c2-replay:" in run(*explicit, "/ltcg", "/useprofile"):
        raise RuntimeError("reused replaced worker")
    print("Verified explicit helper and invalidation", arch, flush=True)
    pgd = work / "retry.pgd"
    for mode in ("/ltcg", "/ltcg:incremental"):
        before = (work / "main.obj").read_bytes()
        alias = work / "alias.pgd"
        os.link(work / "main.obj", alias)
        run(*driver, mode, "/genprofile", "/pgd:alias.pgd", fail=True)
        if before != (work / "main.obj").read_bytes():
            raise RuntimeError("overwrote aliased input")
        alias.unlink()
    # A failed optimization after merging new counts must not consume them twice.
    proof.append("/pgd:retry.pgd")
    run(*proof, "/genprofile")
    run(image, expected=42)
    late = "_late" if arch == "x86" else "late"
    (work / "late.c").write_text(f'#pragma comment(linker, "/include:{late}")\n' + "int absent(void); int late(void) { return absent(); }")
    run(tools / "cl.exe", "/nologo", "/c", "late.c")
    original = image.read_bytes()
    failure = run(*proof, "/useprofile", "late.obj", fail=True)
    if b"absent" not in failure or image.read_bytes() != original:
        raise RuntimeError(f"failed to preserve output: {failure!r}")
    retry = run(*proof, "/useprofile")
    if b"pe-c2-profile-reuse:" not in retry:
        raise RuntimeError(f"expected counts from failed link: {retry!r}")
    log = run(*proof, "/useprofile")
    counts = run(tools / "pgomgr.exe", "/summary", pgd)
    if b"pe-c2-image-replay:" not in log or b"pe-c2-profile-reuse:" not in log:
        raise RuntimeError(f"expected image and profile reuse: {log!r}")
    if not re.search(rb"main\s+1\b", counts):
        raise RuntimeError(f"expected one training run: {counts[:1000]!r}")
    print("Verified one merge across late failure and retry", arch, flush=True)

    # CVTCIL writes the shared compiler database. An open lookup handle
    # prevents it from doing so, and the old digest cannot key a hit.
    run(tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/Zi", "/Fdshared.pdb", "main.c", "part.c")
    run(tools / "lib.exe", "/nologo", "/out:helper.lib", "part.obj")
    for inputs in (["main.obj", "helper.lib"], ["helper.lib", "main.obj"]):
        for _ in range(2):
            log = run(*driver[:-2], *inputs, "/ltcg:off", "/debug", "--cache=perfile")
            run(image, expected=42)
        if b"converted=0 " not in log:
            raise RuntimeError(f"shared PDB conversions missed: {log!r}")
    print("Verified shared /Zi per-file archive conversions", arch, flush=True)


if __name__ == "__main__":
    for root, arch, tools, env in environments():
        if root.name.startswith("14.44."):
            print("Testing", root.name, arch, flush=True)
            with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
                check(Path(sys.argv[1]).resolve(), root, arch, tools, env, Path(directory))
