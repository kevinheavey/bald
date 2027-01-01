"""Stage zlib-rs test-only inputs. Leave each production library untouched."""
from pathlib import Path
import re
import shutil

from measure import digest
from section_source import once

CASE = Path(__file__).with_name("zlib_tests")
QUICK = "f232fcced4dd3016a03378334beef3be1f44e7567eb280ae2300c9f28d53534d"
# Test-module references (property functions, direct crc32fast calls).
SITES = {
    "adler32.rs": (1, 0),
    "crc32.rs": (1, 3),
    "crc32/braid.rs": (5, 7),
    "crc32/combine.rs": (1, 0),
    "deflate/slide_hash.rs": (1, 0),
}


def controls(root, source, manifest, record):
    for name in ("Cargo.toml", "Cargo.lock", "README.md"):
        shutil.copyfile(manifest / name, root / name)
    package = root / "src"
    shutil.copytree(source, package)
    if not record:
        return
    for path, (calls, crcs) in SITES.items():
        file = package / path
        raw = file.read_text()
        for pattern, line in [
            (r"fn test\(data: Vec<u8>\)", "bytes(&data, 0)"),
            (r"fn \w+_is_crc32fast\(v: Vec<u8>, start: u32\)", "bytes(&v, start)"),
            (r"fn slide_is_rust_slide\(v: Vec<u16>, wsize: u16\)", "words(&v, wsize)"),
        ]:
            raw, n = re.subn("(" + pattern + r" -> bool \{)", r"\1" + "\n            crate::record::" + line + ";", raw)
            calls -= n
        if calls or raw.count("crc32fast::Hasher") != crcs:
            raise ValueError(("unexpected test instrumentation", file))
        file.write_text(raw.replace("crc32fast::Hasher", "crate::record::Hasher"))
    add_boundaries(package)
    shutil.copyfile(CASE / "record.rs", package / "record.rs")
    with (package / "lib.rs").open("a") as out:
        out.write("\n#[cfg(test)]\nmod record;\n" + (CASE / "config.rs").read_text())


def add_boundaries(package):
    with (package / "crc32.rs").open("a") as out:
        out.write("\n" + (CASE / "boundaries.rs").read_text())


def replay(root, name, extra=""):
    dst = root / name
    (dst / "src").mkdir(parents=True)
    (dst / "src/lib.rs").write_text((CASE / (name + ".rs")).read_text() + extra)
    (dst / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        f'rattle_library(name="{name}", crate_edition="2021", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"], visibility=["//visibility:public"])\n')
    return f"//{root.name}/{name}"


def stage(root, generated, quickcheck):
    if digest(quickcheck) != QUICK:
        raise ValueError("review the actual QuickCheck macro")
    code = quickcheck.read_text()
    start = code.index("#[macro_export]\nmacro_rules! quickcheck")
    macro = code[start:code.index("\n}", start) + 2]
    check = replay(root, "replay_checks", "\n" + macro + "\n")
    oracle = replay(root, "replay_crc")
    package = root / "zlib_rs"
    shutil.copytree(generated, package)
    build = package / "BUILD.bazel"
    raw = once(build.read_text(), "test_deps = []", f'test_deps = ["{check}", "{oracle}"]')
    build.write_text(raw + '\nrattle_test(name="suite", crate=":zlib_rs", proved=False, cc_deps=[], '
                     'o3=True, fallback=False)\n')
    # Only point test dependencies at the matching captured observations.
    # Stock Rattle exports the same offset macro under core::mem.
    for path, (_, crcs) in {**SITES, "deflate.rs": (0, 0)}.items():
        file = package / "src" / path
        raw = file.read_text()
        if path == "deflate.rs":
            raw = once(raw, "use memoffset::offset_of;", "use core::mem::offset_of;")
        if raw.count("crc32fast::Hasher") != crcs or raw.count("quickcheck::") != (2 if path == "deflate.rs" else 1):
            raise ValueError(("unexpected test imports", file))
        file.write_text(raw.replace("crc32fast::Hasher", "replay_crc::Hasher")
                        .replace("quickcheck::", "replay_checks::"))
    add_boundaries(package / "src")
    with (package / "src/lib.rs").open("a") as out:
        out.write("\n" + (CASE / "config.rs").read_text().replace("quickcheck::", "replay_checks::"))
    return f"//{root.name}/zlib_rs:suite"
