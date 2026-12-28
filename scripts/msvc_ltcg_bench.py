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


def check_reuse(log, *, edited=False):
    from msvc_ltcg_incremental import REUSED
    if REUSED.decode("ascii") in log.splitlines():
        if edited:
            raise RuntimeError("Reused the complete object after a /GL code edit")
        return "reused the complete LTCG object"
    match = re.search(r"(\d+) of (\d+) functions", log)
    # Both LINK and Bald occasionally re-evaluate an inlining decision on
    # unchanged Ninja inputs. The controlled probe checks for exactly zero.
    if not match or not int(match[2]) or int(match[1]) * 100 > int(match[2]):
        raise RuntimeError(f"Expected at least 99% C2 reuse on a warm link, got {log[-1000:]!r}")
    return f"{match[1]} of {match[2]} functions recompiled"


def ninja_edits(ninja, compiler, inputs, env, run, verify):
    """Alternate two bodies of the function handling --version at a fixed object path."""
    source = (ninja / "src/ninja.cc").read_bytes()
    original = rb'printf("%s\n", kNinjaVersion);'
    if source.count(original) != 1:
        raise RuntimeError("Missing Ninja version handler")
    obj = ninja / "edit_ninja.obj"
    edited = [obj.name if arg == "ninja.obj" else arg for arg in inputs]
    variants = []
    for label in (b"-one", b"-two"):
        body = original.replace(b"%s", b"%s" + label)
        (ninja / "src/edit_ninja.cc").write_bytes(source.replace(original, body))
        run(ninja, [*compiler, "src/edit_ninja.cc"], env)
        variants.append((obj.read_bytes(), b"1.12.1" + label))

    def prepare(n):
        data, version = variants[n % 2]
        obj.write_bytes(data)
        return edited, lambda exe: verify(exe, version)

    return prepare


def native_version_edits(ninja, compiler, driver, inputs, flags, env, run):
    """A native edit can change the manifest but leave every C2 function unchanged."""
    from msvc_ltcg_incremental import REUSED
    version = (ninja / "src/version.cc").read_bytes()
    native = [arg for arg in compiler if arg != "/GL"]
    mixed = ["native_version.obj" if arg == "version.obj" else arg for arg in inputs]
    exe = ninja / "native-edit.exe"
    for number in (b"1.12.2", b"1.12.3"):
        # /O2 pools the string under a different COFF symbol for each version.
        (ninja / "src/native_version.cc").write_bytes(version.replace(b"1.12.1", number))
        run(ninja, [*native, "/GL-", "src/native_version.cc"], env)
        for repeat in (False, True):
            log = bytearray()
            run(ninja, [*driver, "/ltcg:incremental", *flags, "/out:" + exe.name, *mixed], env, capture=log)
            run(ninja, [exe, "--version"], env, diagnostic=number)
            run(ninja, [exe, "-n", "-v"], env, diagnostic=b"echo checked")
            if (REUSED in log) != repeat:
                raise RuntimeError(f"Ninja native edit {number!r}, expected reuse {repeat}, got {log!r}")
    print("Ninja native version edits reused the verified object on both repeat links")


def build_ninja(root, compile_args, env, run):
    ninja = fetch(root, "ninja-build/ninja", "1.12.1",
                  "821bdff48a3f683bc4bb3b6f0b5fe7b2d647cf65d52aeb63328c91a6c6df285a")
    # Windows sources from libninja and the CLI, using the shipped re2c output.
    units = """build_log build clean clparser dyndep dyndep_parser debug_flags deps_log
               disk_interface edit_distance eval_env graph graphviz json line_printer
               manifest_parser metrics missing_deps parser state status string_piece_util
               util version subprocess-win32 includes_normalize-win32 msvc_helper-win32
               msvc_helper_main-win32 minidump-win32 ninja lexer depfile_parser""".split()
    compiler = [*compile_args, "/std:c++14", "/TP", "/EHsc", "/utf-8", "/D_WIN32_WINNT=0x0601",
                "/D_CRT_SECURE_NO_WARNINGS"]
    build = [*compiler, *(f"src/{u}.cc" for u in units), "src/getopt.c"]
    run(ninja, build, env)
    inputs = [*(u + ".obj" for u in units), "getopt.obj", "kernel32.lib", "dbghelp.lib",
              "advapi32.lib", "user32.lib", "shell32.lib"]
    (ninja / "build.ninja").write_text("rule test\n  command = echo checked\nbuild out: test\n", encoding="ascii")

    def verify_ninja(exe, version=b"1.12.1"):
        run(ninja, [exe, "--version"], env, diagnostic=version)
        run(ninja, [exe, "-n", "-v"], env, diagnostic=b"echo checked")

    return ninja, compiler, build, inputs, verify_ninja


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

    ninja, compiler, build, inputs, verify_ninja = build_ninja(root, compile_args, env, run)
    edit = ninja_edits(ninja, compiler, inputs, env, run, verify_ninja) if reuse else None
    benchmark(ninja, tools, driver, inputs, flags, rounds, env, verify_ninja, reuse=reuse, edit=edit)
    if reuse:
        native_version_edits(ninja, compiler, driver, inputs, flags, env, run)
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
