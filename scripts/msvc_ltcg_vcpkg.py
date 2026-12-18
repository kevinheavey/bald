"""Compile a pinned vcpkg sample with /GL and link the installed archives."""

import os
from pathlib import Path
from statistics import median
from time import perf_counter

from msvc_ltcg_bench import check_reuse, fetch


PORTS = "brotli bzip2 cjson expat fmt libogg libpng libyaml lz4 pugixml tinyxml2 xxhash zlib zstd".split()
TRIPLET = "x64-bald"
# Take the same Hostx64 compiler as the Native Tools environment. C2 must
# match the producer of the IR even when a newer MSVC is installed.
CONFIG = """set(VCPKG_TARGET_ARCHITECTURE x64)
set(VCPKG_CRT_LINKAGE dynamic)
set(VCPKG_LIBRARY_LINKAGE static)
set(VCPKG_BUILD_TYPE release)
set(VCPKG_PLATFORM_TOOLSET v143)
set(VCPKG_C_FLAGS_RELEASE "/GL")
set(VCPKG_CXX_FLAGS_RELEASE "/GL")
set(VCPKG_LINKER_FLAGS_RELEASE "/LTCG")
"""


def gl_members(archive):
    """Count MSVC anonymous objects at real archive member boundaries."""
    data = archive.read_bytes()
    if not data.startswith(b"!<arch>\n"):
        raise ValueError(f"Not a COFF archive: {archive}")
    at = 8
    count = 0
    while at < len(data):
        start = at + 60
        if data[start-2:start] != b"`\n":
            raise ValueError(f"Invalid member header in {archive} at {at}")
        size = int(data[at+48:at+58])
        if size < 0 or start + size > len(data):
            raise ValueError(f"Invalid member size in {archive} at {at}")
        if (size >= 32 and data[start:start+8] == b"\x00\x00\xff\xff\x01\x00\x64\x86"
                and data[start+12:start+28] == bytes.fromhex("38feb30ca5d9ab4dac9bd6b6222653c2")):
            count += 1
        at = start + size + size % 2
    return count


def libraries(installed):
    archives = set()
    for port in PORTS:
        manifests = list((installed / "vcpkg/info").glob(f"{port}_*_{TRIPLET}.list"))
        if len(manifests) != 1:
            raise RuntimeError(f"Expected one install list for {port}, got {manifests}")
        paths = manifests[0].read_text(encoding="utf-8").splitlines()
        libs = [installed / p for p in paths if p.startswith(f"{TRIPLET}/lib/") and p.lower().endswith(".lib")]
        counts = {lib.name: gl_members(lib) for lib in libs}
        print(port, "x64 /GL members", counts)
        if not sum(counts.values()):
            raise RuntimeError(f"No MSVC /GL members for {port}")
        archives.update(libs)
    return sorted(archives)


def corpus(root, linker, rounds, run):
    source = fetch(root, "microsoft/vcpkg", "2026.10.16",
                   "c905d9c28dc6792c446647081bda071780aefce91cbdebf8eccd619f7fde8541", tag_prefix="")
    env = dict(os.environ, VCPKG_ROOT=str(source), VCPKG_DISABLE_METRICS="1")
    triplets = root / "triplets"
    triplets.mkdir()
    version = os.environ["VCToolsVersion"]
    (triplets / (TRIPLET + ".cmake")).write_text(
        CONFIG + f'set(VCPKG_PLATFORM_TOOLSET_VERSION "{version}")\n', encoding="ascii")
    run(source, "cmd.exe", "/c", "bootstrap-vcpkg.bat", "-disableMetrics", env=env)
    run(source, source / "vcpkg.exe", "install", "--classic", "--no-binarycaching",
        f"--overlay-triplets={triplets}", f"--triplet={TRIPLET}",
        *(f"{port}[core]" for port in PORTS), env=env, timeout=1500)
    installed = source / "installed"
    archives = libraries(installed)
    main = Path(__file__).resolve().parent / "ci/vcpkg-ltcg.cpp"
    run(root, "cl.exe", "/nologo", "/c", "/GL", "/O2", "/MD", "/DNDEBUG", "/utf-8", "/std:c++17", "/EHsc",
        f"/I{installed / TRIPLET / 'include'}", "/Fomain.obj", main)
    run(root, "cl.exe", "/nologo", "/c", "/GL-", "/O2", "/MD", "/DNDEBUG",
        f"/I{installed / TRIPLET / 'include'}", "/Fosparse.obj", main.with_name("vcpkg-ltcg-sparse.c"))
    link = Path(os.environ["VCToolsInstallDir"]) / "bin/Hostx64/x64/link.exe"
    tools = {"LINK": link, "Bald": linker}
    # Keep the library list fixed while varying how much IR is needed.
    link_env = dict(os.environ, VSLANG="1033")
    for mode in ("sparse", "lazy", "whole", "default", "warm"):
        consumer = "sparse.obj" if mode == "sparse" else "main.obj"
        ltcg = "/ltcg:incremental" if mode == "warm" else "/ltcg"
        flags = ["/nologo", ltcg, "/incremental:no", consumer]
        if mode in ("default", "warm"):
            flags.extend(["/opt:ref,icf", f"/libpath:{installed / TRIPLET / 'lib'}",
                          *(f"/defaultlib:{p.name}" for p in archives)])
        elif mode == "whole":
            flags.extend(["/opt:noref,noicf", *(f"/wholearchive:{p}" for p in archives)])
        else:
            flags.extend(["/opt:ref,icf", *archives])
        samples = {name: [] for name in tools}
        order = list(tools)
        for n in range(rounds + 1):
            for name in order:
                exe = root / (f"{mode}-{name}.exe" if mode == "warm" else f"{mode}-{name}-{n}.exe")
                # Report phases on the warmup only. Keep the measured commands
                # free of tracing, especially LINK's verbose per-member timings.
                timing = [] if n else ["/time" if name == "Bald" else "/time+"]
                start = perf_counter()
                log = run(root, tools[name], *flags, *timing, f"/out:{exe.name}", env=link_env)
                elapsed = perf_counter() - start
                if not n:
                    if name == "Bald" and "pe-c2-codegen:" not in log:
                        raise RuntimeError(f"No C2 code generation reported for {mode}")
                    for line in log.splitlines():
                        if any(key in line for key in ("pe-ltcg-", "pe-c2-", "LTCG CodeGen", "Final Total time")):
                            print(f"vcpkg {mode} {name} warmup {line.strip()}")
                elif mode == "warm":
                    total = check_reuse(log)
                    if n == 1:
                        print(f"vcpkg {mode} {name} reused all {total} functions")
                if run(root, exe).strip() != "verified":
                    raise RuntimeError(f"Wrong result from {exe}")
                if n:
                    samples[name].append(elapsed)
            order.reverse()
        for name, times in samples.items():
            print(f"vcpkg {mode} {name} median {median(times):.3f}s", times)
