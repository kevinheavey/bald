"""Run upstream builds from an x64 Native Tools prompt with Bald staged as link.exe."""

import argparse
import contextlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from statistics import median
from time import perf_counter, sleep

from msvc_ltcg_bench import fetch, fetch_zlib


def _unlink_if_exists(path):
    try:
        path.unlink()
    except FileNotFoundError:
        pass


def _unlink_linker(path):
    """Bald's worker still runs from `path` for a moment after its link is done."""
    end = perf_counter() + 60
    while True:
        try:
            return _unlink_if_exists(path)
        except PermissionError:
            if perf_counter() > end:
                raise
            sleep(0.2)


def _clean_outputs(directory, stem):
    for suffix in (".exe", ".pdb", ".ilk", ".iobj", ".ipdb", ".exe.manifest"):
        _unlink_if_exists(directory / (stem + suffix))


def _load_cached_source(root, project):
    meta = root / ".cache-meta.json"
    if not meta.is_file():
        return None
    try:
        data = json.loads(meta.read_text(encoding="ascii"))
    except (OSError, ValueError):
        return None
    if data.get("project") != project or data.get("root") != str(root):
        return None
    name = data.get("source")
    if not isinstance(name, str) or not name or "/" in name or "\\" in name:
        return None
    source = root / name
    return source if source.is_dir() else None


def _write_cache_meta(root, project, source):
    (root / ".cache-meta.json").write_text(
        json.dumps({"project": project, "root": str(root), "source": source.name}),
        encoding="ascii",
    )


def _reset_work_dir(root, linker):
    for entry in root.iterdir():
        if entry == linker:
            continue
        if entry.is_dir():
            shutil.rmtree(entry)
        else:
            entry.unlink()


def run(directory, *args, env=None, timeout=900):
    print(directory.name, subprocess.list2cmdline(args), flush=True)
    result = subprocess.run(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout)
    output = result.stdout.decode(errors="replace")
    if result.returncode:
        # Ninja can finish several verbose commands after a failure. Keep
        # diagnostics near the first failed command, including any C2 output.
        lines = output.splitlines()
        failed = next((i for i, line in enumerate(lines) if line.startswith("FAILED:")), None)
        if failed is not None:
            print("\n".join(line[:1500] for line in lines[failed:failed + 16]))
        errors = [line for line in lines if re.search(r"\berror(?:[: \[]|$)", line, re.I)]
        print("\n".join(line[:1000] for line in errors[:12]))
        print(output[-4000:])
        result.check_returncode()
    return output


def check_link(output, linker, *, ltcg=True, target=""):
    # Confirm the actual command, including the path. Just finding a working
    # executable would miss a build system silently selecting Microsoft LINK.
    log = output.lower().replace("/", "\\")
    commands = [line for line in log.splitlines() if str(linker).lower() in line and target in line]
    gl = re.search(r"[-\\]gl(?!-)\b", log)
    if not commands or (ltcg and (not gl or not any(re.search(r"[-\\]ltcg\b", line) for line in commands))):
        print(output[-3000:])
        raise RuntimeError(f"Missing /GL compilation or /LTCG invocation of {linker}")
    print("Verified", commands[-1].strip()[:180])


def msbuild(directory, project, linker, *options):
    return run(directory, "msbuild", project, "/nologo", "/verbosity:normal",
               "/m", "/p:MultiProcessorCompilation=true",
               "/p:Configuration=Release", "/p:Platform=x64", "/p:PlatformToolset=v143",
               "/p:VCToolsVersion=" + os.environ["VCToolsVersion"],
               "/p:WindowsTargetPlatformVersion=" + os.environ["WindowsSDKVersion"].rstrip("\\"),
               f"/p:LinkToolPath={linker.parent}", f"/p:LinkToolExe={linker.name}", *options)


def lz4(root, linker, generator):
    source = fetch(root, "lz4/lz4", "1.10.0",
                   "537512904744b35e232912055ccf8ec66d768639ff3abe5788d90d792ec5f48b")
    if generator == "cmake":
        build = root / "build"
        run(source, "cmake", "-S", "build/cmake", "-B", build, "-G", "Ninja",
            "-DCMAKE_BUILD_TYPE=Release", "-DBUILD_SHARED_LIBS=OFF",
            "-DCMAKE_POLICY_DEFAULT_CMP0069=NEW", "-DCMAKE_INTERPROCEDURAL_OPTIMIZATION=ON",
            f"-DCMAKE_LINKER:FILEPATH={linker.as_posix()}")
        log = run(build, "cmake", "--build", ".", "--target", "lz4cli", "--verbose")
        exe = build / "lz4.exe"
    else:
        build = source / "build/VS2022"
        log = msbuild(build, "lz4.sln", linker, "/t:lz4")
        exe = build / "bin/x64_Release/lz4.exe"
    check_link(log, linker)
    original = source / "lib/lz4.c"
    run(root, exe, "-q", original, "data.lz4")
    run(root, exe, "-d", "-q", "data.lz4", "restored.c")
    if original.read_bytes() != (root / "restored.c").read_bytes():
        raise RuntimeError("LZ4 round trip failed")


def sqlite(root, linker, rounds):
    source = fetch(root, "sqlite/sqlite", "3.50.4",
                   "74ed9d2e5930d79564d92b838a61f943a9df01403b51f479fb64ce9aa5dca70d",
                   tag_prefix="version-")
    run(source, "nmake", "/nologo", "/f", "Makefile.msc", "sqlite3.c", "shell.c")
    run(source, "cl", "/nologo", "/c", "/O2", "/GL", "/MD", "/DNDEBUG",
        "/DSQLITE_ENABLE_FTS5", "/DSQLITE_ENABLE_RTREE", "/DSQLITE_ENABLE_MATH_FUNCTIONS",
        "/DSQLITE_THREADSAFE=1", "/D_CRT_SECURE_NO_WARNINGS", "sqlite3.c", "shell.c")
    sql = ("create virtual table docs using fts5(body);"
           "insert into docs values('hello world'),('bye world');"
           "select sqlite_version(),count(*),sqrt(25) from docs where docs match 'hello';"
           "pragma integrity_check;")
    tools = {"LINK": Path(os.environ["VCToolsInstallDir"]) / "bin/Hostx64/x64/link.exe", "Bald": linker}
    times = {name: [] for name in tools}
    order = list(tools)
    for n in range(rounds + 1):
        for name in order:
            exe = source / f"{name}-{n}.exe"
            start = perf_counter()
            run(source, tools[name], "/nologo", "/ltcg", "/opt:ref", "/opt:icf",
                "/incremental:no", f"/out:{exe.name}", "sqlite3.obj", "shell.obj")
            elapsed = perf_counter() - start
            if n:
                times[name].append(elapsed)
            output = run(source, exe, ":memory:", sql)
            if output.splitlines() != ["3.50.4|1|5.0", "ok"]:
                raise RuntimeError(f"Unexpected SQLite output from {name}: {output}")
        order.reverse()
    for name, samples in times.items():
        print(f"SQLite {name} median {median(samples):.3f}s", samples)


def llvm(root, linker):
    def needed(path):
        return (path.startswith(("llvm/", "cmake/", "third-party/"))
                and not path.startswith(("llvm/test/", "llvm/unittests/")))

    source = _load_cached_source(root, "llvm")
    build = root / "build"
    cached = (
        source is not None
        and (build / "build.ninja").is_file()
        and (build / "CMakeCache.txt").is_file()
        and f"CMAKE_LINKER:FILEPATH={linker.as_posix()}" in (build / "CMakeCache.txt").read_text(errors="replace")
    )
    if not cached:
        _reset_work_dir(root, linker)
        source = fetch(root, "llvm/llvm-project", "19.1.7",
                       "59abea1c22e64933fad4de1671a61cdb934098793c7a31b333ff58dc41bff36c",
                       tag_prefix="llvmorg-", include=needed)
        _unlink_if_exists(root / "llvm-project.tar.gz")
        run(source, "cmake", "-S", "llvm", "-B", build, "-G", "Ninja",
            "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_INTERPROCEDURAL_OPTIMIZATION_RELEASE=ON",
            f"-DCMAKE_LINKER:FILEPATH={linker.as_posix()}", "-DLLVM_TARGETS_TO_BUILD=X86",
            "-DLLVM_INCLUDE_TESTS=OFF", "-DLLVM_INCLUDE_EXAMPLES=OFF", "-DLLVM_INCLUDE_BENCHMARKS=OFF",
            # The runner has DIA but lacks the ATL headers its reader requires.
            "-DLLVM_ENABLE_DIA_SDK=OFF", "-DLLVM_ENABLE_ZLIB=OFF", "-DLLVM_ENABLE_ZSTD=OFF", "-DLLVM_ENABLE_LIBXML2=OFF")
    else:
        print("Reusing cached LLVM /GL build tree in", root, flush=True)
    # Build in stages so each tool's own link command is checked, even if
    # earlier stages already built table generators or support libraries.
    for tool in ("llvm-undname", "llvm-dis", "llvm-as"):
        if cached:
            # Force one /GL recompile and a fresh Bald /LTCG link for every tool.
            _clean_outputs(build / "bin", tool)
            tool_dir = build / "tools" / tool
            if tool_dir.is_dir():
                for obj in tool_dir.rglob("*.obj"):
                    obj.unlink()
        log = run(build, "cmake", "--build", ".", "--target", tool, "--parallel", "3",
                  "--verbose", timeout=2400)
        check_link(log, linker, target=tool + ".exe")
        if tool == "llvm-undname":
            output = run(build, build / "bin/llvm-undname.exe", "?answer@@YAHXZ")
            if "int __cdecl answer(void)" not in output:
                raise RuntimeError(f"Unexpected MSVC demangling: {output}")
    (build / "answer.ll").write_text("define i32 @answer() { ret i32 42 }\n", encoding="ascii")
    run(build, build / "bin/llvm-as.exe", "answer.ll", "-o", "answer.bc")
    output = run(build, build / "bin/llvm-dis.exe", "answer.bc", "-o", "-")
    if "define i32 @answer()" not in output or "ret i32 42" not in output:
        raise RuntimeError(f"LLVM bitcode round trip failed: {output}")
    _unlink_if_exists(build / "answer.ll")
    _unlink_if_exists(build / "answer.bc")
    _write_cache_meta(root, "llvm", source)


def cpython(root, linker):
    source = fetch(root, "python/cpython", "3.13.7",
                   "f8762e978080e395ffd1d4b3999523e35632d5c17f2a722dfe5a5bc7488c2b4a")
    build = source / "PCbuild"
    # PCbuild compiles binascii with USE_ZLIB_CRC32 even without optional
    # extension projects. Supply its normal zlib sources.
    zlib = fetch_zlib(root)
    for project in ("_freeze_module", "pythoncore", "python"):
        log = msbuild(build, project + ".vcxproj", linker, "/p:IncludeExternals=true", f"/p:zlibDir={zlib}",
                      "/p:PythonForBuild=python", "/p:BuildProjectReferences=false")
        # The bootstrap utility explicitly turns off whole-program optimization.
        check_link(log, linker, ltcg=project != "_freeze_module")
    output = run(source, build / "amd64/python.exe", "-E", "-S", "-c",
                 "import sys,json,zlib; print(sys.version.split()[0], json.loads('[20,22]')[1], zlib.ZLIB_VERSION)")
    if output.strip() != "3.13.7 22 1.3.1":
        raise RuntimeError(f"Unexpected CPython output: {output}")


def openssl(root, linker):
    source = _load_cached_source(root, "openssl")
    cached = (
        source is not None
        and (source / "makefile").is_file()
        and (source / "libcrypto.lib").is_file()
        and (source / "libssl.lib").is_file()
    )
    if not cached:
        _reset_work_dir(root, linker)
        source = fetch(root, "openssl/openssl", "3.5.4",
                       "758b69feed5787dc12d34b0eb29b60d3c9d73d5a64760c62d93a6d26b344d65d",
                       tag_prefix="openssl-")
        _unlink_if_exists(root / "openssl.tar.gz")
        run(source, "perl", "Configure", "VC-WIN64A", "no-asm", "no-shared", "no-tests")
        run(source, "nmake", "/nologo", "build_generated")
    else:
        print("Reusing cached OpenSSL /GL build tree in", root, flush=True)
    # Always relink apps\openssl.exe with the current Bald binary.
    _clean_outputs(source / "apps", "openssl")
    # NMake command-line variables take precedence over the generated makefile.
    # OpenSSL normally uses /Zi. Use /Z7 to keep types in each object.
    log = run(source, "nmake", "/nologo", f'LD="{linker}"',
              "LDFLAGS=/nologo /LTCG /INCREMENTAL:NO /OPT:REF /OPT:ICF",
              r"apps\openssl.exe", env=dict(os.environ, _CL_="/GL /Z7"))
    if str(linker).lower() not in log.lower() or "/LTCG" not in log:
        raise RuntimeError("Missing OpenSSL link command")
    exe = source / "apps/openssl.exe"
    if not run(source, exe, "version").startswith("OpenSSL 3.5.4 "):
        raise RuntimeError("Unexpected OpenSSL version")
    (source / "abc.txt").write_bytes(b"abc")
    expected = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    if not run(source, exe, "dgst", "-sha256", "abc.txt").strip().endswith(expected):
        raise RuntimeError("Incorrect OpenSSL SHA-256 digest")
    _unlink_if_exists(source / "abc.txt")
    _write_cache_meta(root, "openssl", source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    parser.add_argument("project", choices=["cmake", "msbuild", "sqlite", "cpython", "openssl", "llvm", "vcpkg"])
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    with contextlib.ExitStack() as stack:
        if args.work_dir is not None:
            root = args.work_dir.resolve()
            root.mkdir(parents=True, exist_ok=True)
        else:
            root = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="bald-project-")))
        linker = root / "link.exe"
        shutil.copyfile(args.bald, linker)
        if args.work_dir is not None:
            stack.callback(_unlink_linker, linker)
        if args.project == "sqlite":
            sqlite(root, linker, args.rounds)
        elif args.project == "llvm":
            llvm(root, linker)
        elif args.project == "vcpkg":
            from msvc_ltcg_vcpkg import corpus
            corpus(root, linker, args.rounds, run)
        elif args.project == "cpython":
            cpython(root, linker)
        elif args.project == "openssl":
            openssl(root, linker)
        else:
            lz4(root, linker, args.project)
        print(args.project, "passed")


if __name__ == "__main__":
    main()
