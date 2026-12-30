"""Train, optimize and edit upstream LZ4 with both Windows build generators."""
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
project = runpy.run_path("scripts/windows-ltcg-projects.py")
run = project["run"]


def exercise(root, bald, generator):
    src = project["fetch"](root, "lz4/lz4", "1.10.0",
                           "537512904744b35e232912055ccf8ec66d768639ff3abe5788d90d792ec5f48b")
    linker = root / "lld-link.exe"
    shutil.copyfile(bald, linker)
    if generator == "cmake":
        build = root / "build"
        run(src, "cmake", "-S", "build/cmake", "-B", build, "-G", "Ninja",
            "-DCMAKE_BUILD_TYPE=Release", "-DBUILD_SHARED_LIBS=OFF",
            "-DCMAKE_POLICY_DEFAULT_CMP0069=NEW", "-DCMAKE_INTERPROCEDURAL_OPTIMIZATION=ON",
            f"-DCMAKE_LINKER:FILEPATH={linker.as_posix()}")
        exe = build / "lz4.exe"
    else:
        build = src / "build/VS2022"
        exe = build / "bin/x64_Release/lz4.exe"
    original = src / "lib/lz4.c"
    for phase in ("training", "optimize", "edit"):
        mode = "/GENPROFILE" if phase == "training" else "/USEPROFILE"
        # LZ4 shares a compiler PDB across files with identically named static functions.
        ltcg = "/LTCG /DEBUG:FULL" if generator == "msbuild" else "/LTCG"
        os.environ["_LINK_"] = f'{ltcg} {mode} "/PGD:{exe.with_suffix(".pgd")}" /time'
        exe.unlink(missing_ok=True)
        pdb = exe.with_suffix(".pdb")
        pdb.unlink(missing_ok=True)
        if phase == "edit":
            path = src / "programs/lz4cli.c"
            body = path.read_bytes()
            if b"int main(" not in body:
                raise RuntimeError("missing CLI entry")
            start = body.index(b"{", body.index(b"int main(")) + 1
            path.write_bytes(body[:start] + b'\nputs("Bald edited LZ4");\n' + body[start:])
        if generator == "cmake":
            log = run(build, "cmake", "--build", ".", "--target", "lz4cli", "--verbose")
        else:
            log = project["msbuild"](build, "lz4.sln", linker, "/t:lz4")
        os.environ.pop("_LINK_")
        if generator == "msbuild":
            # C2 can inline every call. Both compilands must retain the
            # inline sites even when the standalone procedures disappear.
            modules = run(root, "llvm-pdbutil.exe", "dump", "-symbols", pdb).lower().split("\nmod ")[1:]
            required = ["(lz4_islittleendian)", "(lz4_nbcommonbytes)"]
            if phase == "training":
                required.append("`lz4_nbcommonbytes`")
            owners = [m for m in modules if all(record in m for record in required)]
            if len(owners) != 2:
                raise RuntimeError(f"expected two LZ4 modules with shared debug records in {phase}, got {len(owners)}")
        if phase == "training":
            project["check_link"](log, linker)
        elif "pgort140" in run(root, "dumpbin", "/imports", exe).lower():
            raise RuntimeError("optimization produced another trainer")
        else:
            # CMake's vs_link_exe captures the successful linker's report.
            summary = run(root, "pgomgr", "/summary", exe.with_suffix(".pgd"))
            if "main" not in summary:
                raise RuntimeError(f"missing profile: {summary[:400]}")
        out = run(root, exe, "-q", original, phase + ".lz4")
        if phase == "edit" and "Bald edited LZ4" not in out:
            raise RuntimeError("stale executable")
        run(root, exe, "-d", "-q", phase + ".lz4", phase + ".c")
        if original.read_bytes() != (root / (phase + ".c")).read_bytes():
            raise RuntimeError("LZ4 round trip failed")
        if phase == "training" and not list(exe.parent.glob("*.pgc")):
            raise RuntimeError("the training workload did not save counts")
        print("Verified", generator, phase, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
        exercise(Path(directory), Path(sys.argv[1]).resolve(), sys.argv[2])
