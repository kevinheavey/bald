"""Reproducible /GL application benchmarks for probe-msvc-ltcg.py."""

import hashlib
import tarfile
import urllib.request


def fetch(root, repo, version, digest, *, tag_prefix="v"):
    archive = root / (repo.split("/")[-1] + ".tar.gz")
    url = f"https://codeload.github.com/{repo}/tar.gz/refs/tags/{tag_prefix}{version}"
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {url}")
    archive.write_bytes(data)
    with tarfile.open(archive) as source:
        # GitHub removes a leading v from v1.2.3, but keeps version-1.2.3.
        # Use the verified archive's actual top-level directory.
        names = {member.name.split("/", 1)[0] for member in source}
        if len(names) != 1 or names.intersection({"", ".", ".."}):
            raise ValueError(f"Unexpected archive layout for {url}")
        source.extractall(root, filter="data")
    return root / names.pop()


def fetch_zlib(root):
    return fetch(root, "madler/zlib", "1.3.1",
                 "17e88863f3600672ab49182f217281b6fc4d3c762bde361935e436a95214d05c")


def projects(root, tools, driver, env, rounds, run, benchmark):
    flags = ["/nologo", "/incremental:no", "/opt:ref", "/opt:icf"]
    compile_args = [tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/MD", "/DNDEBUG"]
    zlib = fetch_zlib(root)
    files = sorted(zlib.glob("*.c"))
    run(zlib, [*compile_args, "/I.", "test/example.c", *(p.name for p in files)], env)
    run(zlib, [tools / "lib.exe", "/nologo", "/out:zlib.lib", *(p.stem + ".obj" for p in files)], env)

    def verify_zlib(exe):
        run(zlib, [exe, exe.stem + ".gz"], env, diagnostic=b"large_inflate(): OK")

    benchmark(zlib, tools, driver, ["example.obj", "zlib.lib"], flags, rounds, env, verify_zlib)

    ninja = fetch(root, "ninja-build/ninja", "1.12.1",
                  "821bdff48a3f683bc4bb3b6f0b5fe7b2d647cf65d52aeb63328c91a6c6df285a")
    # Windows sources from libninja and the CLI, using the shipped re2c output.
    units = """build_log build clean clparser dyndep dyndep_parser debug_flags deps_log
               disk_interface edit_distance eval_env graph graphviz json line_printer
               manifest_parser metrics missing_deps parser state status string_piece_util
               util version subprocess-win32 includes_normalize-win32 msvc_helper-win32
               msvc_helper_main-win32 minidump-win32 ninja lexer depfile_parser""".split()
    run(ninja, [*compile_args, "/std:c++14", "/TP", "/EHsc", "/utf-8", "/D_WIN32_WINNT=0x0601",
                "/D_CRT_SECURE_NO_WARNINGS", *(f"src/{u}.cc" for u in units), "src/getopt.c"], env)
    inputs = [*(u + ".obj" for u in units), "getopt.obj", "kernel32.lib", "dbghelp.lib",
              "advapi32.lib", "user32.lib", "shell32.lib"]
    (ninja / "build.ninja").write_text("rule test\n  command = echo checked\nbuild out: test\n", encoding="ascii")

    def verify_ninja(exe):
        run(ninja, [exe, "--version"], env, diagnostic=b"1.12.1")
        run(ninja, [exe, "-n", "-v"], env, diagnostic=b"echo checked")

    benchmark(ninja, tools, driver, inputs, flags, rounds, env, verify_ninja)
