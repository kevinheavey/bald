"""Reproducible /GL application benchmarks for probe-msvc-ltcg.py."""

import hashlib
import re
import tarfile
import urllib.request


def fetch(root, repo, version, digest, *, tag_prefix="v", include=None):
    archive = root / (repo.split("/")[-1] + ".tar.gz")
    url = f"https://codeload.github.com/{repo}/tar.gz/refs/tags/{tag_prefix}{version}"
    checksum = hashlib.sha256()
    with urllib.request.urlopen(url, timeout=180) as response, archive.open("wb") as out:
        while chunk := response.read(1024 * 1024):
            checksum.update(chunk)
            out.write(chunk)
    if checksum.hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {url}")
    # A monorepo can contain hundreds of thousands of unrelated files.
    # Extract only the requested trees, using the archive's actual root.
    names = set()
    with tarfile.open(archive, "r|gz") as source:
        for member in source:
            top, _, path = member.name.partition("/")
            names.add(top)
            if len(names) != 1 or top in ("", ".", ".."):
                raise ValueError(f"Unexpected archive layout for {url}")
            if include is None or include(path):
                source.extract(member, root, filter="data")
    return root / names.pop()


def fetch_zlib(root):
    return fetch(root, "madler/zlib", "1.3.1",
                 "17e88863f3600672ab49182f217281b6fc4d3c762bde361935e436a95214d05c")


def check_reuse(log):
    from msvc_ltcg_incremental import REUSED
    if REUSED.decode("ascii") in log.splitlines():
        return "reused the complete LTCG object"
    match = re.search(r"(\d+) of (\d+) functions", log)
    # Both LINK and Bald occasionally re-evaluate an inlining decision on
    # unchanged Ninja inputs. The controlled probe checks for exactly zero.
    if not match or not int(match[2]) or int(match[1]) * 100 > int(match[2]):
        raise RuntimeError(f"Expected at least 99% C2 reuse on a warm link, got {log[-1000:]!r}")
    return f"{match[1]} of {match[2]} functions recompiled"


def projects(root, tools, driver, env, rounds, run, benchmark, debug_check=None):
    reuse = "/ltcg" in driver
    flags = ["/nologo", "/incremental:no", "/opt:ref", "/opt:icf"]
    compile_args = [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/MD", "/DNDEBUG"]
    zlib = fetch_zlib(root)
    files = sorted(zlib.glob("*.c"))
    run(zlib, [*compile_args, "/I.", "test/example.c", *(p.name for p in files)], env)
    run(zlib, [tools / "lib.exe", "/nologo", "/out:zlib.lib", *(p.stem + ".obj" for p in files)], env)

    def verify_zlib(exe):
        run(zlib, [exe, exe.stem + ".gz"], env, diagnostic=b"large_inflate(): OK")

    benchmark(zlib, tools, driver, ["example.obj", "zlib.lib"], flags, rounds, env, verify_zlib, reuse=reuse)

    ninja = fetch(root, "ninja-build/ninja", "1.12.1",
                  "821bdff48a3f683bc4bb3b6f0b5fe7b2d647cf65d52aeb63328c91a6c6df285a")
    # Windows sources from libninja and the CLI, using the shipped re2c output.
    units = """build_log build clean clparser dyndep dyndep_parser debug_flags deps_log
               disk_interface edit_distance eval_env graph graphviz json line_printer
               manifest_parser metrics missing_deps parser state status string_piece_util
               util version subprocess-win32 includes_normalize-win32 msvc_helper-win32
               msvc_helper_main-win32 minidump-win32 ninja lexer depfile_parser""".split()
    build = [*compile_args, "/std:c++14", "/TP", "/EHsc", "/utf-8", "/D_WIN32_WINNT=0x0601",
             "/D_CRT_SECURE_NO_WARNINGS", *(f"src/{u}.cc" for u in units), "src/getopt.c"]
    run(ninja, build, env)
    inputs = [*(u + ".obj" for u in units), "getopt.obj", "kernel32.lib", "dbghelp.lib",
              "advapi32.lib", "user32.lib", "shell32.lib"]
    (ninja / "build.ninja").write_text("rule test\n  command = echo checked\nbuild out: test\n", encoding="ascii")

    def verify_ninja(exe):
        run(ninja, [exe, "--version"], env, diagnostic=b"1.12.1")
        run(ninja, [exe, "-n", "-v"], env, diagnostic=b"echo checked")

    benchmark(ninja, tools, driver, inputs, flags, rounds, env, verify_ninja, reuse=reuse)
    if reuse and debug_check:
        # Keep the release benchmark on its original inputs. Build fresh
        # /Z7 objects and compare the two full links on the same files.
        from msvc_ltcg_incremental import procedure_owners
        run(ninja, [*build, "/Z7"], env)
        benchmark(ninja, tools, driver, inputs, [*flags, "/debug:full"], rounds, env, verify_ninja, full_debug=True)
        modules = {name.encode().lower() for name in inputs if name.endswith(".obj")}

        def records(name):
            counts = debug_check(ninja, name, sources=["build.cc", "ninja.cc", "graph.cc"])
            owners = procedure_owners((ninja / (name + ".txt")).read_bytes(), modules)
            if not owners:
                raise RuntimeError(f"missing Ninja procedure owners in {name}")
            return counts, owners

        reference, known = records(f"link-debug-{rounds}")
        observed, owners = records(f"bald-debug-{rounds}")
        if observed != reference or known != owners:
            raise RuntimeError(f"Ninja PDBs differ: {reference} vs {observed}, "
                               f"{sum((known - owners).values())} missing, {sum((owners - known).values())} extra")
        print("Ninja full debug records and procedure owners matched LINK", observed, sum(owners.values()))
    return zlib
