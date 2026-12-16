"""Validate eager x86-64 symbol resolution against glibc in fresh processes."""

import argparse
import ctypes as ct
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


# The first sibling exports a weak definition competing with the second's
# strong one. The leaf competes with the second sibling for a different name.
SOURCES = {
    "leaf": """
.data
.globl dyn_tie, dyn_bfs, dyn_tree
dyn_tie: .quad 200
dyn_bfs: .quad 300
dyn_tree: .quad 75
""",
    "left": """
.data
.weak dyn_tie
dyn_tie: .quad 20
.globl old, current
old: .quad 7
current: .quad 9
.symver old,dyn_data@V1,remove
.symver current,dyn_data@@V2,remove
.text
.globl dyn_call
dyn_call:
leal 100(%rdi), %eax
ret
""",
    "right": """
.data
.balign 8
.globl dyn_tie, dyn_bfs, dyn_guard, dyn_refs
.protected dyn_guard
dyn_tie: .quad 23
dyn_bfs: .quad 25
dyn_guard: .quad 88
dyn_refs:
.quad dyn_tie
.quad dyn_guard
.quad dyn_tree
""",
    "root": """
.data
.globl dyn_slots, dyn_guard
.weak dyn_weak
.symver prev,dyn_data@V1
dyn_slots:
.quad prev
.quad dyn_data
.quad dyn_weak
.quad dyn_bfs
.quad dyn_tie
dyn_guard: .quad 69
.text
.globl dyn_run
dyn_run:
mov dyn_data@GOTPCREL(%rip), %rax
mov (%rax), %edi
jmp dyn_call@PLT
""",
}

VERSION_SCRIPT = """
V1 { global: dyn_data; };
V2 { global: dyn_data; } V1;
"""


def soname(role):
    return f"bald_{role}.so"


def link(linker, directory, role, style, source, needed, versions=None, *, pack=False):
    obj = directory / f"{role}.o"
    subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)
    args = [linker, "-shared", "-soname", soname(role), "-z", "now",
            f"--hash-style={style}", "-o", directory / soname(role), obj]
    if pack:
        args.extend(["-z", "pack-relative-relocs"])
    if versions:
        script = directory / "versions.map"
        script.write_text(versions)
        args.append(f"--version-script={script}")
    args.append("--no-as-needed")
    args.extend(directory / soname(dep) for dep in needed)
    subprocess.run(args, check=True)


def build(linker, directory, style, siblings, legacy=False):
    directory.mkdir()
    link(linker, directory, "leaf", style, SOURCES["leaf"], [])
    link(linker, directory, "right", style, SOURCES["right"], ["leaf"])
    root = SOURCES["root"]
    if legacy:
        # Link against an unversioned library, then replace it before loading.
        root = root.replace(".symver prev,dyn_data@V1", "").replace(".quad prev", ".quad dyn_data")
        old = ".data\n.globl dyn_data\ndyn_data: .quad 7\n.text\n.globl dyn_call\ndyn_call: ret\n"
        link(linker, directory, "left", style, old, ["leaf"])
    else:
        link(linker, directory, "left", style, SOURCES["left"], ["leaf"], VERSION_SCRIPT)
    link(linker, directory, "root", style, root, siblings)
    if legacy:
        link(linker, directory, "left", style, SOURCES["left"], ["leaf"], VERSION_SCRIPT)


def sections(path):
    headers = subprocess.check_output(["readelf", "-SW", path], text=True)
    return {name: (int(addr, 16), int(off, 16)) for name, addr, off in re.findall(
        r"\]\s+(\.\S+)\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)", headers)}


class LinkMap(ct.Structure):
    pass


LinkMap._fields_ = [
    ("bias", ct.c_uint64), ("name", ct.c_char_p),
    ("dynamic", ct.c_void_p), ("next", ct.POINTER(LinkMap)),
]


def loaded(root):
    # dlinfo's RTLD_DI_LINKMAP gives the real load biases and insertion order.
    dlinfo = ct.CDLL(None).dlinfo
    dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.POINTER(LinkMap))]
    link = ct.POINTER(LinkMap)()
    if dlinfo(root._handle, 2, ct.byref(link)) != 0:
        raise RuntimeError("dlinfo failed")
    while link:
        yield Path(os.fsdecode(link.contents.name)), link.contents.bias
        link = link.contents.next


def observe(directory, first, variant):
    """The oracle uses the assembly offsets and sections, never a relocation row."""
    legacy = variant == "legacy"
    interposed = variant == "interposed"
    stripped = variant == "no-versions"
    path = directory / soname("root")
    root = ct.CDLL(str(path), mode=os.RTLD_NOW)
    scope = dict(loaded(root))
    second = "right" if first == "left" else "left"
    bfs = [directory / soname(role) for role in ("root", first, second, "leaf")]
    if list(scope) != bfs:
        raise RuntimeError(f"unexpected loaded objects: {list(scope)}")
    if root.dyn_run() != {"legacy": 107, "interposed": 145, "normal": 109, "packed": 109, "no-versions": 109}[variant]:
        raise RuntimeError("wrong GOT data or PLT call")

    dlvsym = ct.CDLL(None).dlvsym
    dlvsym.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_char_p]
    dlvsym.restype = ct.c_void_p
    provider = ct.CDLL(str(directory / soname("left")), mode=os.RTLD_NOW | os.RTLD_NOLOAD)
    old, current = [dlvsym(provider._handle, b"dyn_data", v) for v in (b"V1", b"V2")]
    default = ct.addressof(ct.c_uint64.in_dll(root, "dyn_data"))
    if stripped:
        if not default or ct.c_uint64.from_address(default).value != 9:
            raise RuntimeError("unversioned provider did not supply the default")
        old = current = default
    elif not old or not current or current == old or (not interposed and current != default):
        raise RuntimeError("incorrect version aliases")
    elif [ct.c_uint64.from_address(p).value for p in (old, current)] != [7, 9]:
        raise RuntimeError("incorrect versioned values")

    addr = {name: loc for name, (loc, _) in sections(path).items()}
    right = directory / soname("right")
    base = sections(right)[".data"][0]
    left = directory / soname("left")
    tie = scope[left] + sections(left)[".data"][0] if first == "left" else scope[right] + base
    call = ct.cast(root.dyn_call, ct.c_void_p).value
    leaf = directory / soname("leaf")
    tree = scope[leaf] + sections(leaf)[".data"][0] + 16
    print("compat" if stripped else "accept")
    # Permute the candidates independently of the dynamic search order.
    for p in (path, leaf, right, left):
        print("file", p, scope[p])
    print("order", *(p.name for p in bfs))

    def word(owner, site, kind, symbol, version, addend, expected):
        observed = ct.c_uint64.from_address(scope[owner] + site).value
        if observed != expected:
            raise RuntimeError(f"{owner.name} site {site:x}: {observed} != {expected}")
        print("word", owner.name, site, kind, symbol, version, addend, observed)

    v1, v2, preferred = ("-", "-", old) if legacy else ("V1", "V2", current)
    if interposed:
        if default != scope[right] + base + 48:
            raise RuntimeError("wrong unversioned preemptor")
        old = preferred = default
    word(path, addr[".got"], "glob", "dyn_data", v2, 0, preferred)
    word(path, addr[".got.plt"] + 24, "jump", "dyn_call", "-", 0, call)
    for i, (name, version, value) in enumerate([
        ("dyn_data", v1, old), ("dyn_data", v2, preferred), ("dyn_weak", "-", 0),
        ("dyn_bfs", "-", scope[right] + base + 8), ("dyn_tie", "-", tie),
    ]):
        word(path, addr[".data"] + i * 8, "absolute", name, version, 0, value)
    word(right, base + 24, "absolute", "dyn_tie", "-", 0, tie)
    word(right, base + 32, "relr" if variant == "packed" else "relative", "-", "-", base + 16, scope[right] + base + 16)
    word(right, base + 40, "absolute", "dyn_tree", "-", 0, tree)


def observe_manifest(directory, first, mode="normal"):
    text = subprocess.check_output(
        [sys.executable, __file__, "--observe", directory, first, mode], text=True,
        stderr=subprocess.PIPE if mode == "no-versions" else None,
        env={**os.environ, "LD_LIBRARY_PATH": str(directory)})
    manifest = directory / "native"
    manifest.write_text(text)
    return manifest


def reject(directory, label, text):
    # Require the intended check to fail. A malformed case should never
    # pass merely because the later live-memory comparison failed.
    checks = {
        "missing-version": "missing provider version",
        "missing-strong": "unresolved symbol",
        "need-hash": "Vernaux hash or flags",
        "need-next": "invalid Verneed chain",
        "need-aux": "empty version name",
        "def-hash": "Verdef hash",
        "def-next": "unmapped version table",
        "def-aux": "unmapped version table",
        "unknown-index": "invalid symbol version",
        "gnu-bloom": "incomplete dynamic hash",
        "sysv-bucket": "incomplete dynamic hash",
        "wrong-version": "word mismatch",
        "wrong-order": "scope mismatch",
        "missing-leaf": "unresolved dependency queue",
        "wrong-word": "word mismatch",
    }
    reason = checks[directory.name if label == "invalid" else label]
    manifest = directory / label
    manifest.write_text(text.replace("accept\n", f"reject {reason}\n", 1))
    return manifest


def loader_refusals(linker, good):
    # Valid ELF inputs with invalid contracts. Confirm glibc refuses each
    # combination before submitting it to the independent checker.
    for label, message in [("missing-version", "V1"), ("missing-strong", "dyn_weak")]:
        directory = good.parent / label
        build(linker, directory, "both", ["left", "right"])
        text = good.read_text().replace(str(good.parent), str(directory))
        if label == "missing-version":
            link(linker, directory, "left", "both", SOURCES["left"].replace("V1", "V3"),
                 ["leaf"], VERSION_SCRIPT.replace("V1", "V3"))
            # A different file has V1, but cannot discharge left's requirement.
            # Give the replay this other definition's address, so lookup alone
            # would agree and only the named provider check detects the error.
            rescue = "\n.globl rescue\nrescue: .quad 7\n.symver rescue,dyn_data@V1,remove\n"
            link(linker, directory, "right", "both", SOURCES["right"] + rescue,
                 ["leaf"], "V1 { global: dyn_data; };\n")
            right = directory / soname("right")
            bias = next(int(line.split()[-1]) for line in text.splitlines()
                        if line.startswith(f"file {right} "))
            fallback = bias + sections(right)[".data"][0] + 48
            text = re.sub(r"absolute dyn_data V1 0 [0-9]+", f"absolute dyn_data V1 0 {fallback}", text)
        else:
            # Resolve the symbol at link time so its VERSYM is global (1).
            # The later library upgrade drops that definition.
            extra = "\n.globl dyn_weak\ndyn_weak: .quad 11\n"
            link(linker, directory, "right", "both", SOURCES["right"] + extra, ["leaf"])
            link(linker, directory, "root", "both", SOURCES["root"].replace(".weak dyn_weak", ""),
                 ["left", "right"])
            link(linker, directory, "right", "both", SOURCES["right"], ["leaf"])
        process = subprocess.run(
            [sys.executable, "-c", "import ctypes,sys; ctypes.CDLL(sys.argv[1])",
             directory / soname("root")], capture_output=True, text=True,
            env={**os.environ, "LD_LIBRARY_PATH": str(directory)})
        if process.returncode != 1 or "OSError:" not in process.stderr or message not in process.stderr:
            raise RuntimeError(f"unexpected loader result for {label}: {process.stderr}")
        yield reject(directory, "invalid", text)


def corruptions(good):
    """Only the Lean checker reads corrupted files."""
    directory = good.parent
    text = good.read_text()
    for role, section, offset, label in [
        ("root", ".gnu.version_r", 16, "need-hash"),
        ("root", ".gnu.version_r", 12, "need-next"),
        ("root", ".gnu.version_r", 8, "need-aux"),
        ("left", ".gnu.version_d", 28 + 8, "def-hash"),
        ("left", ".gnu.version_d", 16, "def-next"),
        ("left", ".gnu.version_d", 12, "def-aux"),
        ("left", ".gnu.version", 2, "unknown-index"),
        ("left", ".gnu.hash", 16, "gnu-bloom"),
        ("left", ".hash", 8, "sysv-bucket"),
    ]:
        path = directory / soname(role)
        bad = bytearray(path.read_bytes())
        pos = sections(path)[section][1] + offset
        if label in ("gnu-bloom", "sysv-bucket"):
            size = 8 if label == "gnu-bloom" else 4 * struct.unpack_from("<I", bad, pos - 8)[0]
            bad[pos:pos+size] = bytes(size)
        else:
            bad[pos] ^= 0x40
        out = directory / f"{label}.so"
        out.write_bytes(bad)
        yield reject(directory, label, text.replace(str(path), str(out)))
    yield reject(directory, "wrong-version", text.replace("dyn_data V1", "dyn_data V2"))
    yield reject(directory, "wrong-order", text.replace("bald_left.so bald_right.so",
                                                         "bald_right.so bald_left.so"))
    yield reject(directory, "missing-leaf", "".join(
        line for line in text.splitlines(True) if not (line.startswith("file ") and "bald_leaf.so" in line)))
    yield reject(directory, "wrong-word", text.replace("dyn_weak - 0 0", "dyn_weak - 0 1"))


def unversioned_provider(directory, good):
    try:
        return observe_manifest(directory, "left", "no-versions")
    except subprocess.CalledProcessError as error:
        # glibc 2.39 still asserts when the *named* provider loses DT_VERSYM.
        # Do not accept a generic loader failure or an observer mismatch.
        if (os.confstr("CS_GNU_LIBC_VERSION") != "glibc 2.39" or error.returncode != 127
                or "dl-lookup.c:" not in error.stderr
                or "check_match: Assertion" not in error.stderr
                or "! _dl_name_match_p (version->filename, map)" not in error.stderr):
            raise
    # Replay the compatibility policy even on this older loader. Reuse the
    # successful versioned run's biases, with left's two aliases now pointing
    # at the third data word. The sole function starts at .text as before.
    print("glibc 2.39 refused a versionless upgrade; replaying the compatibility policy separately")
    text = good.read_text().replace(str(good.parent), str(directory))
    left = directory / soname("left")
    bias = next(int(line.split()[-1]) for line in text.splitlines() if line.startswith(f"file {left} "))
    layout = sections(left)
    data = bias + layout[".data"][0] + 16
    call = bias + layout[".text"][0]
    text, refs = re.subn(r"dyn_data V[12] 0 [0-9]+", lambda m: m[0].rsplit(" ", 1)[0] + f" {data}", text)
    text, calls = re.subn(r"jump dyn_call - 0 [0-9]+", f"jump dyn_call - 0 {call}", text)
    if (refs, calls) != (3, 1):
        raise RuntimeError("unexpected baseline relocation sites")
    manifest = directory / "compat"
    manifest.write_text(text.replace("accept\n", "compat\n", 1))
    return manifest


def cases(linker, directory):
    for style in ("gnu", "sysv", "both"):
        for first, second in [("left", "right"), ("right", "left")]:
            case = directory / f"{style}-{first}"
            build(linker, case, style, [first, second])
            yield observe_manifest(case, first)
    packed = directory / "packed"
    build(linker, packed, "both", ["left", "right"])
    link(linker, packed, "right", "both", SOURCES["right"], ["leaf"], pack=True)
    yield observe_manifest(packed, "left", "packed")
    cycle = directory / "cycle"
    build(linker, cycle, "both", ["left", "right"])
    link(linker, cycle, "leaf", "both", SOURCES["leaf"], ["root"])
    yield observe_manifest(cycle, "left")
    legacy = directory / "legacy"
    build(linker, legacy, "both", ["left", "right"], legacy=True)
    yield observe_manifest(legacy, "left", "legacy")
    shifted = directory / "renumbered"
    build(linker, shifted, "both", ["left", "right"])
    link(linker, shifted, "left", "both", SOURCES["left"], ["leaf"], "V0 {};\n" + VERSION_SCRIPT)
    yield observe_manifest(shifted, "left")
    # An unversioned interposer can override explicit versions under glibc.
    # Both old and current references then point to the same definition.
    interposed = directory / "interposed"
    build(linker, interposed, "both", ["right", "left"])
    extra = "\n.globl dyn_data\ndyn_data: .quad 45\n"
    link(linker, interposed, "right", "both", SOURCES["right"] + extra, ["leaf"])
    yield observe_manifest(interposed, "right", "interposed")
    # glibc 2.41 permits the library to have no version definition table at all.
    # Strict checking still requires the original two named definitions.
    plain = directory / "no-versions"
    build(linker, plain, "both", ["left", "right"])
    source = SOURCES["left"].replace(".symver old,dyn_data@V1,remove", "").replace(
        ".symver current,dyn_data@@V2,remove", ".globl dyn_data\n.set dyn_data,current")
    link(linker, plain, "left", "both", source, ["leaf"])
    good = directory / "both-left" / "native"
    yield unversioned_provider(plain, good)
    yield from loader_refusals(linker, good)
    yield from corruptions(good)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=3, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        directory, first, variant = args.observe
        observe(Path(directory), first, variant)
        return
    with tempfile.TemporaryDirectory() as tmp:
        manifests = list(cases(args.linker, Path(tmp)))
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynReplay.lean", *manifests], check=True)
        print(f"Checked {len(manifests)} dynamic binding manifests")


if __name__ == "__main__":
    main()
