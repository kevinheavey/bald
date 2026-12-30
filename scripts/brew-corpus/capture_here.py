#!/usr/bin/env python3
"""Build LLVM on this Mac, without a guest, and keep the inputs of its links as `capture.py` does. Only for sources that you trust.

  capture_here.py --config release|debug --dir DIR [--targets all] [--projects 'clang;mlir']

Nothing outside DIR and a new directory in /private/tmp is changed. COMPILER_PATH makes only this build's compilers find the recorder instead
of Apple's ld. The options are those of Homebrew's recipe, but zstd, Z3 and Homebrew's patch are left out, so all inputs are LLVM's own.
DIR gets an archive for `guests.py pack`. See README.md."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"vcpkg-corpus")]
import capture
import machine

FORMULA = "llvm"
CLT = Path(machine.CLT)
LEVEL = dict(release="-Os -DNDEBUG", debug="-O0 -g")


def options(config, projects, targets, sdk):
    kind = config.upper()
    return ["-G", "Ninja", f"-DCMAKE_BUILD_TYPE={config.capitalize()}", f"-DCMAKE_C_FLAGS_{kind}={LEVEL[config]}", f"-DCMAKE_CXX_FLAGS_{kind}={LEVEL[config]}",
            f"-DCMAKE_C_COMPILER={CLT}/usr/bin/clang", f"-DCMAKE_CXX_COMPILER={CLT}/usr/bin/clang++", f"-DCMAKE_OSX_SYSROOT={sdk}",
            f"-DLLVM_ENABLE_PROJECTS={projects}", "-DLLVM_ENABLE_RUNTIMES=compiler-rt;libcxx;libcxxabi;libunwind;openmp", f"-DLLVM_TARGETS_TO_BUILD={targets}",
            "-DLLVM_POLLY_LINK_INTO_TOOLS=ON", "-DLLVM_BUILD_EXTERNAL_COMPILER_RT=ON", "-DLLVM_LINK_LLVM_DYLIB=ON", "-DLLVM_BUILD_LLVM_C_DYLIB=ON",
            "-DLLVM_ENABLE_EH=OFF", "-DLLVM_ENABLE_RTTI=ON", "-DLLVM_ENABLE_LIBCXX=ON", "-DLLVM_ENABLE_FFI=ON", f"-DFFI_INCLUDE_DIR={sdk}/usr/include/ffi",
            f"-DFFI_LIBRARY_DIR={sdk}/usr/lib", "-DLLVM_ENABLE_Z3_SOLVER=OFF", "-DLLVM_ENABLE_ZSTD=OFF", "-DLLVM_INCLUDE_BENCHMARKS=OFF",
            "-DLLVM_INCLUDE_DOCS=OFF", "-DLLVM_INCLUDE_TESTS=OFF", "-DLLVM_INSTALL_UTILS=ON", "-DLLVM_OPTIMIZED_TABLEGEN=ON",
            "-DLLVM_USE_RELATIVE_PATHS_IN_FILES=ON", "-DLLVM_SOURCE_PREFIX=.", "-DCLANG_USE_XCSELECT=ON", "-DLIBCXX_PSTL_BACKEND=libdispatch",
            "-DLLVM_ENABLE_BINDINGS=OFF", "-DCMAKE_IGNORE_PREFIX_PATH=/opt/homebrew;/usr/local", "-DLLVM_PARALLEL_LINK_JOBS=2",
            "-DBUILTINS_CMAKE_ARGS="+";".join(f"-DCOMPILER_RT_ENABLE_{name}OS=OFF" for name in ("I", "WATCH", "TV"))]


def tools_here():
    package = machine.output_of(["pkgutil", "--pkg-info=com.apple.pkg.CLTools_Executables"])
    return dict(macos=machine.output_of(["sw_vers", "-productVersion"]), clt=re.search(r"version: (\S+)", package)[1],
                ld=re.search(r"PROJECT:(\S+)", machine.output_of([CLT/"usr/bin/ld", "-v"]))[1],
                clang=machine.output_of([CLT/"usr/bin/clang", "--version"]).split("\n")[0], homebrew="none")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--config", choices=LEVEL, required=True)
    parser.add_argument("--dir", type=Path, required=True, help="has formulae.json, from `plan.py snapshot`; its name is a number")
    parser.add_argument("--projects", default="clang;clang-tools-extra;mlir;polly")
    parser.add_argument("--targets", default="all")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--build", nargs="*", default=[], metavar="TARGET", help="build only these (default: everything)")
    args = parser.parse_args()
    folder = args.dir.resolve()
    info = {row["name"]: row for row in json.loads((folder/"formulae.json").read_bytes())}[FORMULA]
    archive = folder/info["source"]["url"].rsplit("/", 1)[-1]
    if not archive.exists():
        part = archive.with_name(f".{archive.name}")
        subprocess.run(["curl", "-fsSL", "-A", "link-corpus", "-o", part, info["source"]["url"]], check=True)
        part.rename(archive)
    with open(archive, "rb") as file:
        if hashlib.file_digest(file, "sha256").hexdigest() != info["source"]["checksum"]:
            sys.exit(f"{archive} has another checksum")
    # Named as Homebrew names its own, by which the dataset tells what an input was built from.
    base = Path(f"/private/tmp/{FORMULA}-{time.strftime('%Y%m%d')}-{os.getpid()}-{secrets.token_hex(3)}")
    source, build, home, own = base/"src", base/"build", base/"home", base/"ld"
    for path in (source, home, own):
        path.mkdir(parents=True)
    work, out = Path(f"{base}.records"), Path(f"{base}.out")
    log = out/"logs"/f"{FORMULA}.log"
    log.parent.mkdir(parents=True)
    subprocess.run(["tar", "-xf", archive, "-C", source, "--strip-components", "1"], check=True)
    shutil.copy(HERE/"guest/ld-shim.py", own)
    (own/"ld-apple").symlink_to(CLT/"usr/bin/ld")
    (own/"ld").write_text(f"#!/bin/sh\nexec {sys.executable} -I {own}/ld-shim.py \"$@\"\n")
    (own/"ld").chmod(0o755)
    (own/"mode").write_text("capture\n")
    sdk = os.path.realpath(CLT/"SDKs/MacOSX.sdk")
    # Nothing of the user's: neither variables nor the home directory.
    env = {"PATH": f"{own}:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin", "HOME": str(home), "TMPDIR": str(home), "DEVELOPER_DIR": str(CLT), "LANG": "C",
           "COMPILER_PATH": str(own), "CORPUS_LD": str(own/"ld"), "CORPUS_OPT": str(own), "CORPUS_WORK": str(work)}
    os.environ["DEVELOPER_DIR"] = str(CLT)
    tools, start = tools_here(), time.time()
    (out/"system.json.gz").write_bytes(gzip.compress(json.dumps({**tools, **capture.inventory()}).encode(), 6, mtime=0))
    with open(log, "wb") as file:
        for command in (["cmake", "-S", source/"llvm", "-B", build, *options(args.config, args.projects, args.targets, sdk)],
                        ["nice", "-n", "10", "cmake", "--build", build, "-j", str(args.jobs), *(word for name in args.build for word in ("--target", name))]):
            if code := subprocess.run(command, env=env, stdin=subprocess.DEVNULL, stdout=file, stderr=file).returncode:
                sys.exit(f"{command[0]}: {code}. See {log}; {base}* stays")
    capture.WORK, capture.TOOLS = work, own
    unit = capture.keep(FORMULA, info["version"], args.config, tools, {FORMULA: info}, out)
    print(f"{FORMULA} {info['version']}: {len(unit['links'])} links, {time.time()-start:.0f} s", flush=True)
    if outside := {path for link in unit["links"] for path in link["files"] if path.startswith("/") and not path.startswith(f"{base}/")}:
        sys.exit(f"inputs from elsewhere: {sorted(outside)[:5]}")
    # The links are done again without what was built. The recorder and Apple's ld stay.
    shutil.rmtree(build)
    shutil.rmtree(source)
    shutil.rmtree(work)
    capture.again(unit, out, Path(f"{base}.again"))
    (out/"units").mkdir()
    (out/"units"/f"{FORMULA}.json").write_text(json.dumps(unit))
    (out/"failures.json").write_text("{}")
    needed = {sha for link in unit["links"] for sha in link["files"].values()}
    for path in (out/"files").glob("*/*"):
        if path.name not in needed:
            path.unlink()
    own_name = Path.home().name.encode()
    if named := [path for path in [*(out/"files").glob("*/*"), *(out/"units").iterdir()] if any(word in path.read_bytes() for word in (b"/Users/", own_name))]:
        sys.exit(f"these name this Mac's user: {named[:3]}")
    result = f"{FORMULA}: {len(unit['links'])} links repeated from the kept files; left out {len(unit['left_out'])}"
    print(result, flush=True)
    for output, reason in unit["left_out"][:20]:
        print(f"  {output}: {reason[:300]}")
    part = folder/f".{args.config}-{FORMULA}.tar"
    with tarfile.open(part, "w") as tar:
        for name in ("units", "files", "system.json.gz", "failures.json", "logs"):
            # Not who made the files here.
            tar.add(out/name, name, filter=lambda info: info.replace(uid=0, gid=0, uname="", gname="", deep=False))
    part.rename(folder/f"{args.config}-{FORMULA}.tar")
    # Where `guests.py pack` reads which formulae an archive has.
    (folder/f"{args.config}-{FORMULA}.log").write_text(result+"\n")
    for path in (base, out, Path(f"{base}.again")):
        shutil.rmtree(path, ignore_errors=True)


if __name__ == "__main__":
    main()
