#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Build seed inputs for the cargo-fuzz targets and merge those that add coverage.

The committed ELF corpora grew from x86-64 GCC objects. This builds small
objects, shared objects and archives for every architecture whose toolchain is
installed, COFF and Mach-O inputs through clang, and harvests linker scripts,
version scripts and module definitions embedded in the test suites.

Usage:  uv run --script fuzz/seed-corpora.py [--merge] [--stage DIR] [TARGET ...]

Without --merge the candidates stay in the staging directory. With --merge each
target's candidates go through `cargo fuzz run TARGET -- -merge=1`, which copies
only inputs that add coverage into fuzz/corpus/TARGET under their SHA-1 names.
Missing toolchains are skipped, so a run adds what the host can build.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FUZZ = ROOT / "fuzz"

C_SOURCE = r"""
__thread int tls_value = 7;
int common_value;
extern int external_function(int);
extern int external_data;
static int (*pointer)(int) = external_function;
const char *message = "a string for the merge section";
int table[10] = {1, 2, 3};
int helper(int x) { return external_function(x) + x * 2 + external_data; }
int twin_a(int x) { return x * 7 + 3; }
int twin_b(int x) { return x * 7 + 3; }
__attribute__((weak)) int weak_function(void) { return 1; }
__attribute__((section("registry"), used)) static const int registered = 5;
__attribute__((constructor)) static void initialize(void) { common_value = 1; }
int uses_everything(void) { return pointer(1) + tls_value + table[2] + weak_function(); }
"""

VERSION_SCRIPT = "V1 { global: helper; twin_*; local: *; };\nV2 { global: uses_everything; } V1;\n"

# (name, compiler argv prefix). Each must accept -c, -fPIC, -shared.
ELF_TOOLCHAINS = [
    ("x86_64", ["gcc"]),
    ("i386", ["gcc", "-m32"]),
    ("aarch64", ["aarch64-linux-gnu-gcc"]),
    ("riscv64", ["riscv64-linux-gnu-gcc"]),
    ("ppc64le", ["powerpc64le-linux-gnu-gcc"]),
    ("ppc64", ["powerpc64-linux-gnu-gcc"]),
    ("ppc", ["powerpc-linux-gnu-gcc"]),
    ("s390x", ["s390x-linux-gnu-gcc"]),
    ("arm", ["arm-linux-gnueabihf-gcc"]),
    ("m68k", ["m68k-linux-gnu-gcc"]),
    ("sh4", ["sh4-linux-gnu-gcc"]),
    ("sparc64", ["sparc64-linux-gnu-gcc"]),
    ("loongarch64", ["clang", "--target=loongarch64-linux-gnu"]),
    ("i386-clang", ["clang", "--target=i386-linux-gnu"]),
    ("sparcv9-clang", ["clang", "--target=sparcv9-linux-gnu"]),
]


def run(argv, cwd) -> bool:
    try:
        return subprocess.run(argv, cwd=cwd, capture_output=True).returncode == 0
    except FileNotFoundError:
        return False


def available(argv) -> bool:
    return shutil.which(argv[0]) is not None


class Stage:
    def __init__(self, root: Path):
        self.root = root
        self.counts: dict[str, int] = {}

    def add(self, target: str, data: bytes, prefix: bytes = b"") -> None:
        data = prefix + data
        if not data:
            return
        directory = self.root / target
        directory.mkdir(parents=True, exist_ok=True)
        path = directory / hashlib.sha1(data).hexdigest()
        if not path.exists():
            path.write_bytes(data)
            self.counts[target] = self.counts.get(target, 0) + 1

    def add_file(self, target: str, path: Path, prefix: bytes = b"") -> None:
        if path.is_file():
            self.add(target, path.read_bytes(), prefix)


def elf(stage: Stage, work: Path) -> None:
    (work / "a.c").write_text(C_SOURCE)
    (work / "v.map").write_text(VERSION_SCRIPT)
    for name, cc in ELF_TOOLCHAINS:
        if not available(cc):
            continue
        objects = []
        for flavour, flags in [
            ("pic", ["-O1", "-fPIC", "-ffunction-sections", "-fdata-sections"]),
            ("nopic", ["-O0", "-fno-pic"]),
            ("debug", ["-O1", "-g1", "-fno-pic"]),
        ]:
            out = work / f"{name}-{flavour}.o"
            if run([*cc, *flags, "-c", "a.c", "-o", out.name], work):
                objects.append(out)
                for target in ("parse_object", "scan_member"):
                    stage.add_file(target, out)
        so = work / f"{name}.so"
        if run([*cc, "-O1", "-fPIC", "-shared", "-nostdlib", "-Wl,--version-script=v.map", "a.c", "-o", so.name], work):
            stage.add_file("shared_object", so)
        if len(objects) >= 2 and shutil.which("ar"):
            archive = work / f"{name}.a"
            thin = work / f"{name}-thin.a"
            if run(["ar", "rcs", archive.name, *(o.name for o in objects[:2])], work):
                # The parse_archive harness reads its first byte as the thin flag.
                stage.add_file("parse_archive", archive, b"\0")
            if run(["ar", "rcsT", thin.name, *(o.name for o in objects[:2])], work):
                stage.add_file("parse_archive", thin, b"\1")


def coff(stage: Stage, work: Path) -> None:
    if not shutil.which("clang"):
        return
    (work / "a.c").write_text(C_SOURCE.replace("__thread ", "__declspec(thread) "))
    objects = []
    for name, target in [
        ("x64", "x86_64-pc-windows-msvc"),
        ("arm64", "aarch64-pc-windows-msvc"),
        ("x86", "i686-pc-windows-msvc"),
        ("mingw", "x86_64-w64-mingw32"),
        ("arm64ec", "arm64ec-pc-windows-msvc"),
    ]:
        for level in ("-O0", "-O2"):
            out = work / f"{name}{level}.obj"
            if run(["clang", f"--target={target}", level, "-ffunction-sections", "-c", "a.c", "-o", out.name], work):
                objects.append(out)
                stage.add_file("coff_input", out)
    if shutil.which("llvm-lib") and len(objects) >= 2:
        if run(["llvm-lib", "/out:a.lib", objects[0].name, objects[2].name], work):
            stage.add_file("coff_input", work / "a.lib")
    if shutil.which("llvm-dlltool"):
        (work / "a.def").write_text("LIBRARY a.dll\nEXPORTS\n  helper\n  table DATA\n  hidden @7 NONAME\n")
        for machine in ("i386:x86-64", "arm64", "i386"):
            if run(["llvm-dlltool", "-m", machine, "-d", "a.def", "-l", "imp.lib"], work):
                stage.add_file("coff_input", work / "imp.lib")


TBD = """--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos ]
install-name:    '/usr/lib/libfuzz.dylib'
current-version: 1.2.3
exports:
  - targets:         [ x86_64-macos, arm64-macos ]
    symbols:         [ _helper, _table ]
    weak-symbols:    [ _weak_function ]
    objc-classes:    [ Widget ]
...
"""


def macho(stage: Stage, work: Path) -> None:
    if not shutil.which("clang"):
        return
    (work / "a.c").write_text(C_SOURCE.replace('section("registry")', 'section("__DATA,registry")'))
    slices = []
    for arch in ("arm64", "x86_64"):
        for level in ("-O0", "-O2"):
            out = work / f"{arch}{level}.o"
            if run(["clang", f"--target={arch}-apple-macos11", level, "-c", "a.c", "-o", out.name], work):
                stage.add_file("macho_input", out)
        dylib = work / f"{arch}.dylib"
        if run(
            [
                "clang", f"--target={arch}-apple-macos11", "-fuse-ld=lld", "-dynamiclib", "-nostdlib",
                "-Wl,-undefined,dynamic_lookup", "a.c", "-o", dylib.name,
            ],
            work,
        ):
            stage.add_file("macho_input", dylib)
            slices.append(dylib)
    lipo = shutil.which("llvm-lipo") or shutil.which("llvm-lipo-18")
    if lipo and len(slices) == 2 and run([lipo, "-create", *(s.name for s in slices), "-output", "fat.dylib"], work):
        stage.add_file("macho_input", work / "fat.dylib")
    stage.add("macho_input", TBD.encode())


def strings(paths):
    """String literals (raw and ordinary) of Rust sources, unescaped."""
    # Comments and char literals such as '"' would otherwise misalign quotes.
    literal = re.compile(r"""//[^\n]*|b?'(?:[^'\\\n]|\\.[^']*)'|\br(#*)"(.*?)"\1|"((?:[^"\\]|\\.)*)\"""", re.S)
    for path in paths:
        text = path.read_text(errors="ignore")
        for match in literal.finditer(text):
            if match.group(2) is not None:
                yield match.group(2)
            elif match.group(3) is not None:
                value = match.group(3)
                for escaped, plain in (("\\n", "\n"), ("\\t", "\t"), ('\\"', '"'), ("\\\\", "\\")):
                    value = value.replace(escaped, plain)
                yield value


def harvest(stage: Stage) -> None:
    sources = sorted(ROOT.glob("crates/*/tests/**/*.rs"))
    script = re.compile(r"\b(SECTIONS|MEMORY|PHDRS|OVERLAY|INSERT|OUTPUT_FORMAT|ENTRY)\b")
    version = re.compile(r"\b(global|local)\s*:")
    definition = re.compile(r"^\s*(EXPORTS|LIBRARY|NAME|HEAPSIZE|STACKSIZE)\b", re.M)
    for value in strings(sources):
        # Skip format! templates; their braces are placeholders.
        if not 8 < len(value) < 4000 or "{}" in value or "{{" in value:
            continue
        if script.search(value):
            stage.add("linker_script", value.encode())
        if version.search(value):
            stage.add("version_script", value.encode())
        if definition.search(value):
            stage.add("pe_text_input", value.encode())
    for path in ROOT.glob("crates/*/tests/**/*.t"):
        stage.add_file("linker_script", path)
    for path in ROOT.glob("crates/*/src/*.ld"):
        stage.add_file("linker_script", path)
    for path in ROOT.glob("crates/*/tests/**/*.def"):
        stage.add_file("pe_text_input", path)


# Each dictionary: ([(source globs, literal filter)], fixed tokens).
DICTIONARIES = {
    "arguments": (
        [
            (["crates/bald-args*/src/**/*.rs"], r"--?[A-Za-z][A-Za-z0-9_.-]*=?"),
            (["crates/bald-args-values/src/**/*.rs"], r"[a-z][a-z0-9-]{2,}=?"),
        ],
        ["\0", "-z", "-m", "-o", "@", ",", "=", "-Wl,", "--", "elf_x86_64", "i386pep", "0x"],
    ),
    "linker_script": (
        [(["crates/bald-script-parse*/src/**/*.rs", "crates/bald-script-name-lex/src/**/*.rs"], r"[A-Z_][A-Z0-9_]{1,}")],
        ["{", "}", "(", ")", ";", ":", "=", "+=", "-=", "*=", "/=", "<<=", ">>=", "&=", "|=", "<<", ">>",
         "&&", "||", "==", "!=", "<=", ">=", "?", ",", ">", "AT>", "*(", "/DISCARD/", ".", "0x", "K", "M",
         "/*", "*/", "\"", ".text", ".data", ".bss", "*(.text*)", "INPUT_SECTION_FLAGS("],
    ),
    "version_script": (
        [(["crates/bald-version-script*/src/**/*.rs", "crates/bald-symbol-pattern/src/**/*.rs"], r"[A-Za-z+]{2,}:?")],
        ["{", "}", ";", "*", "?", "[", "]", "[!", "global:", "local:", "extern", "\"C\"", "\"C++\"",
         "\"Java\"", "/*", "*/", "#", "_Z", "_ZN", "operator", "::", "V1", "VERS_1.0"],
    ),
    "pe_text_input": (
        [(["crates/bald-pe-definition*/src/**/*.rs", "crates/bald-pe-export-request/src/**/*.rs"], r"[A-Z][A-Z_=]{2,}")],
        ["=", "==", "@", ",", ";", "\"", ",DATA", ",PRIVATE", ",NONAME", ",CONSTANT", ",@", "BASE=", "\n"],
    ),
    "llvm_yaml": (
        [(["crates/bald-vfs-overlay/src/**/*.rs", "crates/bald-llvm-yaml/src/**/*.rs"], r"[a-z][a-z-]{2,}")],
        ["---", "...", "- ", ": ", "!", "&a", "*a", "|", "|-", ">", ">+", "'", "\"", "{", "}", "[", "]", "#",
         "%YAML 1.2", "%TAG", "? ", "\t", "\n  ", "~", "null", "<<"],
    ),
    "macho_input": (
        [(["crates/bald-macho-tbd-syntax/src/**/*.rs"], r"[a-z][a-z0-9-]{2,}")],
        ["--- !tapi-tbd", "--- !tapi-tbd-v3", "tbd-version:", "targets:", "install-name:", "exports:",
         "symbols:", "x86_64-macos", "arm64-macos", "arm64e-macos", "[ ", " ]", "\xcf\xfa\xed\xfe",
         "\xca\xfe\xba\xbe", "!<arch>\n", "__TEXT", "__DATA", "__text", "__LINKEDIT"],
    ),
    "response_file": (
        [],
        ["\"", "'", "\\", "\\\"", " ", "\t", "\n", "\r\n", "@", "@file", "#", "\\\n", "--", "-o"],
    ),
}


def dictionaries() -> None:
    """Write libFuzzer dictionaries from the parsers' own keyword literals."""
    directory = FUZZ / "dictionaries"
    directory.mkdir(exist_ok=True)
    for target, (sources, fixed) in DICTIONARIES.items():
        tokens = set(fixed)
        for globs, pattern in sources:
            accept = re.compile(pattern)
            paths = sorted({path for glob in globs for path in ROOT.glob(glob)})
            tokens.update(value for value in strings(paths) if accept.fullmatch(value))
        lines = ["# Generated by fuzz/seed-corpora.py; edit DICTIONARIES there.\n"]
        for token in sorted(tokens):
            encoded = "".join(
                f"\\{char}" if char in '"\\' else char if " " <= char <= "~" else f"\\x{ord(char):02x}"
                for char in token.encode("latin-1", "backslashreplace").decode("latin-1")
            )
            lines.append(f'"{encoded}"\n')
        (directory / f"{target}.dict").write_text("".join(lines))
        print(f"{target}.dict: {len(tokens)} tokens")


def merge(target: str, staged: Path) -> None:
    corpus = FUZZ / "corpus" / target
    corpus.mkdir(parents=True, exist_ok=True)
    before = len(list(corpus.iterdir()))
    subprocess.run(
        [
            "cargo", "+nightly", "fuzz", "run", target, str(corpus), str(staged),
            "--target", "x86_64-unknown-linux-gnu", "--", "-merge=1", "-rss_limit_mb=4096", "-timeout=10",
        ],
        cwd=FUZZ,
        check=True,
        capture_output=True,
    )
    after = len(list(corpus.iterdir()))
    print(f"  {target}: merged {after - before} of {len(list(staged.iterdir()))} candidates")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("targets", nargs="*", help="limit merging to these targets")
    parser.add_argument("--merge", action="store_true", help="merge coverage-adding candidates into fuzz/corpus")
    parser.add_argument("--stage", type=Path, help="staging directory (default: a temporary one)")
    args = parser.parse_args()
    stage_dir = args.stage or Path(tempfile.mkdtemp(prefix="bald-seeds-"))
    stage = Stage(stage_dir)
    with tempfile.TemporaryDirectory(prefix="bald-seed-build-") as work:
        work = Path(work)
        for build in (elf, coff, macho):
            directory = work / build.__name__
            directory.mkdir()
            build(stage, directory)
    harvest(stage)
    dictionaries()
    for target, count in sorted(stage.counts.items()):
        print(f"{target}: {count} candidates")
    print(f"staged in {stage_dir}")
    if args.merge:
        for staged in sorted(stage_dir.iterdir()):
            if not args.targets or staged.name in args.targets:
                merge(staged.name, staged)
        if not args.stage:
            shutil.rmtree(stage_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main())
