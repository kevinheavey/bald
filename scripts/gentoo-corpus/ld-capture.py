#!/usr/bin/python3
"""Linker shim installed inside Gentoo corpus build roots.

Installed as `ld`, `ld.bfd`, `ld.lld` and `x86_64-pc-linux-gnu-ld` in GCC's
libexec directory and in /usr/local/bin. Without /etc/corpus/mode the shim
behaves like the stock toolchain (GNU ld for `ld`). With a mode file it
selects the reference linker (`lld` or `bfd`), runs it with an extra
`--dependency-file`, and records the invocation and a content-addressed copy
of every input before the build can delete it.

The record keeps the original argument bytes, working directory, response
files, every file the linker opened (with symlink chains), the exit status,
diagnostics and the output digest. Inputs are stored once per SHA-256 as
Zstandard frames in the shared store.
"""

from __future__ import annotations

import glob
import hashlib
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
import time

# run-builds.py wrap_linkers moves LLVM's ld.lld here and puts this shim in
# its place, so clang's -fuse-ld=lld is captured too.
LLD = "/usr/lib/llvm/23/corpus-bin/ld.lld"
if not os.path.exists(LLD):  # a root prepared before 2026-12-17
    LLD = "/usr/lib/llvm/23/bin/ld.lld"
BFD = "/usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd"
MODE_FILE = "/etc/corpus/mode"
# Linker under test for run-tests.py's second arm: a directory holding the
# linker as ld.lld and ld.bfd (it picks its flavour from its name).
TEST_LINKER_DIR = "/usr/lib/corpus/test-linker"
RECORDS = "/corpus/records"
STORE = "/corpus/store"
HCACHE = "/corpus/hcache"
QUERY_FLAGS = {"--version", "-version", "--help", "-V"}
MAX_STDERR = 64 * 1024
ARCHIVE_NAME_REF = re.compile(r"^/\d+\s*:?$")

try:
    from compression import zstd  # Python 3.14
except ImportError:  # pragma: no cover - fallback for older interpreters
    zstd = None


AS_CAPTURE = "/usr/lib/corpus/as-capture/as"
# While this exists, record what each link wrote but none of its inputs.
OUTPUTS_ONLY_FILE = "/etc/corpus/outputs-only"


def real_linker(name: str, mode: str | None) -> tuple[str, str]:
    """Return (flavor, path) for the invoked name under the configured mode.
    Modes test-lld and test-bfd run the linker under test instead, under the
    same flavour the reference would have had."""
    test = mode is not None and mode.startswith("test-")
    if name == "ld.bfd" or name.endswith("-ld.bfd"):
        flavor = "bfd"
    elif name == "ld.lld" or name.endswith("-ld.lld"):
        flavor = "lld"
    else:
        flavor = "lld" if mode in ("lld", "test-lld") else "bfd"
    if test:
        return flavor, os.path.join(TEST_LINKER_DIR, f"ld.{flavor}")
    if flavor == "lld" and LLD.endswith("/bin/ld.lld") and os.path.realpath(LLD) == os.path.realpath(__file__):
        raise SystemExit(f"{LLD}: missing original ld.lld in corpus-bin")
    return flavor, LLD if flavor == "lld" else BFD


def read_mode() -> str | None:
    try:
        with open(MODE_FILE) as f:
            value = f.read().strip()
    except OSError:
        return None
    return value if value in ("lld", "bfd", "test-lld", "test-bfd") else None


def parse_depfile(text: str) -> list[str]:
    """Parse a make-style dependency file (one rule) into its prerequisites."""
    # Join continuation lines, then split on unescaped whitespace.
    tokens: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c == "\\" and i + 1 < n:
            nxt = text[i + 1]
            if nxt == "\n":
                i += 2
                if cur:
                    tokens.append("".join(cur))
                    cur = []
                continue
            if nxt in " \t#:\\":
                cur.append(nxt)
                i += 2
                continue
        if c == "$" and i + 1 < n and text[i + 1] == "$":
            cur.append("$")
            i += 2
            continue
        if c == "\n":
            # End of the first logical line: the main rule. Later lines are
            # phony "path:" rules emitted by LLD.
            break
        if c in " \t":
            if cur:
                tokens.append("".join(cur))
                cur = []
            i += 1
            continue
        cur.append(c)
        i += 1
    if cur:
        tokens.append("".join(cur))
    # The first token(s) up to and including the one ending in ':' are targets.
    for idx, tok in enumerate(tokens):
        if tok.endswith(":"):
            return tokens[idx + 1 :]
    return []


def parse_response_file(text: str) -> list[str]:
    """Split a response file as libiberty's buildargv does (GCC, GNU ld, LLD)."""
    args: list[str] = []
    cur: list[str] = []
    have = False
    quote = None
    i = 0
    while i < len(text):
        c = text[i]
        if c == "\\" and i + 1 < len(text):
            cur.append(text[i + 1])
            have = True
            i += 2
            continue
        if quote:
            if c == quote:
                quote = None
            else:
                cur.append(c)
            i += 1
            continue
        if c in "'\"":
            quote = c
            have = True
        elif c.isspace():
            if have:
                args.append("".join(cur))
                cur, have = [], False
        else:
            cur.append(c)
            have = True
        i += 1
    if have:
        args.append("".join(cur))
    return args


# File-valued options GNU ld 2.47 reads without listing the file in its
# --dependency-file (LLD lists all of these). Checked: --version-script,
# --dynamic-list, --export-dynamic-symbol-list, --just-symbols and -T are
# listed.
UNLISTED_FILE_OPTIONS = ("-retain-symbols-file", "--retain-symbols-file")


def unlisted_file_args(args: list[str]) -> list[str]:
    out = []
    for i, a in enumerate(args):
        for opt in UNLISTED_FILE_OPTIONS:
            if a == opt and i + 1 < len(args):
                out.append(args[i + 1])
            elif a.startswith(opt + "="):
                out.append(a[len(opt) + 1:])
    return out


def ld_so_conf_files(path: str = "/etc/ld.so.conf", depth: int = 0) -> list[str]:
    """/etc/ld.so.conf and the files it includes. GNU ld reads them to find
    the DT_NEEDED entries of shared inputs, and its dependency file does
    not list them."""
    try:
        with open(path, encoding="utf-8", errors="surrogateescape") as f:
            lines = f.read().splitlines()
    except OSError:
        return []
    out = [path]
    for line in lines:
        words = line.split("#", 1)[0].split()
        if len(words) >= 2 and words[0] == "include" and depth < 4:
            for pattern in words[1:]:
                if not pattern.startswith("/"):
                    pattern = os.path.join(os.path.dirname(path), pattern)
                for inc in sorted(glob.glob(pattern)):
                    out.extend(ld_so_conf_files(inc, depth + 1))
    return out


def expand_args(args: list[str], cwd: str, depth: int = 0) -> list[str]:
    """Arguments with @response files expanded (recursively, as linkers do)."""
    out: list[str] = []
    for a in args:
        if a.startswith("@") and len(a) > 1 and depth < 8:
            path = a[1:] if os.path.isabs(a[1:]) else os.path.join(cwd, a[1:])
            try:
                with open(path, encoding="utf-8", errors="surrogateescape") as f:
                    out.extend(expand_args(parse_response_file(f.read()), cwd, depth + 1))
                continue
            except OSError:
                pass
        out.append(a)
    return out


def assembler_options(options: str) -> str:
    """Add the assembler wrapper where GCC will keep it out of the dump prefix."""
    # GCC 16's LTO plugin can read through the end of COLLECT_GCC_OPTIONS
    # after -dumpdir. Appending a path there breaks -save-temps when the
    # plugin tries to open its .lto_wrapper_args file. Preserve the driver's
    # option order, including earlier -B search directories.
    extra = f"'-B' '{os.path.dirname(AS_CAPTURE)}/'"
    before, flag, rest = options.partition("'-dumpdir'")
    if flag:
        return before + extra + " " + flag + rest
    return (options + " " + extra).lstrip()


def plugin_paths(args: list[str]) -> list[str]:
    """Linker plugins named on the command line (GNU ld loads them)."""
    paths = []
    for i, a in enumerate(args):
        if a in ("-plugin", "--plugin") and i + 1 < len(args):
            paths.append(args[i + 1])
        elif a.startswith(("-plugin=", "--plugin=")):
            paths.append(a.split("=", 1)[1])
    return paths


def output_path(argv: list[str]) -> str:
    out = "a.out"
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("-o", "--output") and i + 1 < len(argv):
            out = argv[i + 1]
            i += 2
            continue
        if a.startswith("--output="):
            out = a[len("--output=") :]
        elif a.startswith("-o") and len(a) > 2 and not a.startswith("-o-"):
            out = a[2:]
        i += 1
    return out


def file_digest(path: str, st: os.stat_result) -> str:
    key = f"{st.st_dev}:{st.st_ino}:{st.st_size}:{st.st_mtime_ns}:{st.st_ctime_ns}"
    kh = hashlib.sha256(key.encode()).hexdigest()
    cpath = os.path.join(HCACHE, kh[:2], kh)
    try:
        with open(cpath) as f:
            return f.read().strip()
    except OSError:
        pass
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    digest = h.hexdigest()
    os.makedirs(os.path.dirname(cpath), exist_ok=True)
    tmp = f"{cpath}.{os.getpid()}"
    with open(tmp, "w") as f:
        f.write(digest)
    os.replace(tmp, cpath)
    return digest


def store_object(path: str, digest: str) -> str:
    """Store `path` under its digest; return the digest of the bytes stored."""
    dest = os.path.join(STORE, digest[:2], digest + ".zst")
    if os.path.exists(dest):
        return digest
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(dest), prefix=".tmp-")
    try:
        h = hashlib.sha256()
        with os.fdopen(fd, "wb") as out, open(path, "rb") as src:
            if zstd is not None:
                comp = zstd.ZstdCompressor(level=6)
                while chunk := src.read(1 << 20):
                    h.update(chunk)
                    out.write(comp.compress(chunk))
                out.write(comp.flush())
            else:
                data = src.read()
                h.update(data)
                out.write(subprocess.run(["zstd", "-q", "-6", "-c"], input=data,
                                         stdout=subprocess.PIPE, check=True).stdout)
        actual = h.hexdigest()
        if actual != digest:
            # The file changed after hashing; store what was actually read.
            dest = os.path.join(STORE, actual[:2], actual + ".zst")
            os.makedirs(os.path.dirname(dest), exist_ok=True)
        os.replace(tmp, dest)
        return actual
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def symlink_chain(abspath: str) -> list[dict]:
    """Every symlink met while resolving abspath, including directories.

    Resolution is physical: ".." applies to the resolved parent, as the
    kernel does. Restoring these links (in order) recreates the lookup.
    """
    chain: list[dict] = []
    pending = [c for c in abspath.split("/") if c]
    cur = "/"
    hops = 0
    while pending:
        comp = pending.pop(0)
        if comp == ".":
            continue
        if comp == "..":
            cur = os.path.dirname(cur) or "/"
            continue
        cand = os.path.join(cur, comp)
        try:
            is_link = os.path.islink(cand)
        except OSError:
            is_link = False
        if not is_link:
            cur = cand
            continue
        hops += 1
        if hops > 40:
            break
        target = os.readlink(cand)
        if not any(c["link"] == cand for c in chain):
            chain.append({"link": cand, "target": target})
        if target.startswith("/"):
            cur = "/"
        pending = [c for c in target.split("/") if c] + pending
    return chain


def thin_archive_members(path: str) -> list[str]:
    """Member paths of a GNU thin archive, relative to the archive's dir."""
    try:
        with open(path, "rb") as f:
            if f.read(8) != b"!<thin>\n":
                return []
            data = f.read()
    except OSError:
        return []
    members = []
    names = b""
    pos = 0
    while pos + 60 <= len(data):
        hdr = data[pos : pos + 60]
        name = hdr[:16].decode("utf-8", "surrogateescape").rstrip()
        try:
            size = int(hdr[48:58].decode().strip() or "0")
        except ValueError:
            break
        body = pos + 60
        if name in ("/", "/SYM64/"):
            pos = body + size + (size & 1)  # symbol table is stored
            continue
        if name == "//":
            names = data[body : body + size]
            pos = body + size + (size & 1)
            continue
        ref = name[1:].rstrip("/").strip() if name.startswith("/") else ""
        if ref.isdigit():
            # Long-name reference "/OFFSET"; GNU ar may end the field in "/".
            off = int(ref)
            end = names.find(b"/\n", off)
            member = names[off : end if end >= 0 else None].decode("utf-8", "surrogateescape")
        else:
            member = name[:-1] if name.endswith("/") else name
        members.append(member)
        pos = body  # thin members have no data in the archive
    base = os.path.dirname(path)
    return [m if m.startswith("/") else os.path.normpath(os.path.join(base, m)) for m in members]


def describe_input(path: str, cwd: str) -> dict:
    abspath = path if os.path.isabs(path) else os.path.normpath(os.path.join(cwd, path))
    entry: dict = {"path": path}
    chain = symlink_chain(abspath)
    if chain:
        entry["symlinks"] = chain
    real = os.path.realpath(abspath)
    try:
        st = os.stat(real)
    except OSError as e:
        entry["error"] = f"stat: {e.strerror}"
        return entry
    if not os.path.isfile(real):
        entry["error"] = "not a regular file"
        return entry
    digest = store_object(real, file_digest(real, st))
    entry["sha256"] = digest
    entry["size"] = st.st_size
    if real != abspath:
        entry["real"] = real
    return entry


def elf_info(path: str) -> dict:
    """Read ELF32/ELF64 type and GNU build ID in either byte order."""
    try:
        with open(path, "rb") as f:
            data = f.read(64)
            if len(data) < 16 or data[:4] != b"\x7fELF":
                return {"output_kind": "non-elf"}
            if data[4] not in (1, 2) or data[5] not in (1, 2):
                return {"output_kind": "elf-other-class"}
            wide = data[4] == 2
            if len(data) < (64 if wide else 52):
                return {"output_kind": "non-elf"}
            order = "<" if data[5] == 1 else ">"
            ident = struct.Struct(order + "III")
            word = struct.Struct(order + ("Q" if wide else "I")).unpack_from
            etype, = struct.unpack_from(order + "H", data, 16)
            info: dict = {"output_kind": {1: "rel", 2: "exec", 3: "dyn"}.get(etype, f"type{etype}")}
            phoff, shoff = struct.unpack_from(order + ("QQ" if wide else "II"), data, 32 if wide else 28)
            phsize, phnum, shsize, shnum = struct.unpack_from(order + "4H", data, 54 if wide else 42)
            length = os.fstat(f.fileno()).st_size

            def read(off: int, size: int, limit: int) -> bytes:
                if size > limit or off + size > length:
                    return b""
                f.seek(off)
                return f.read(size)

            if shoff and not shnum:  # Extended section count in shdr[0].sh_size.
                zero = read(shoff, shsize, 1 << 16)
                if len(zero) >= (64 if wide else 40):
                    shnum, = word(zero, 32 if wide else 20)
            # PT_NOTE first. It usually saves reading a large section table and
            # works for stripped executables that have no section table at all.
            for off, stride, count, minimum, kind_at, kind, offset_at, size_at in (
                (phoff, phsize, phnum, 56 if wide else 32, 0, 4, 8 if wide else 4, 32 if wide else 16),
                (shoff, shsize, shnum, 64 if wide else 40, 4, 7, 24 if wide else 16, 32 if wide else 20),
            ):
                if not off or stride < minimum or not count:
                    continue
                table = read(off, stride * count, 16 << 20)
                for base in range(0, len(table) - stride + 1, stride):
                    if struct.unpack_from(order + "I", table, base + kind_at)[0] != kind:
                        continue
                    notes = read(word(table, base + offset_at)[0], word(table, base + size_at)[0], 1 << 20)
                    pos = 0
                    while pos + 12 <= len(notes):
                        namesz, descsz, ntype = ident.unpack_from(notes, pos)
                        name = pos + 12
                        desc = name + ((namesz + 3) & ~3)
                        if desc + descsz > len(notes):
                            break
                        if ntype == 3 and namesz == 4 and notes[name : name + 4] == b"GNU\0" and descsz:
                            info["output_build_id"] = notes[desc : desc + descsz].hex()
                            return info
                        pos = desc + ((descsz + 3) & ~3)
            return info
    except OSError:
        return {}


def failed_gnu_operands(args: list[str], cwd: str) -> list[str]:
    """GNU ld can fail while parsing options, before --trace opens any object.

    Keep the object arguments as well as linker and version scripts.
    Skip potential values of unknown options. In particular a preexisting
    -o or -soname path may look like an input.
    """
    files = []
    standalone = {
        "-r", "-pie", "-no-pie", "-shared", "-static", "-Bstatic", "-Bdynamic",
        "--as-needed", "--no-as-needed", "--start-group", "--end-group",
        "--whole-archive", "--no-whole-archive", "--push-state", "--pop-state",
        "--eh-frame-hdr", "--build-id", "--gc-sections", "--no-gc-sections",
        "--color-diagnostics", "--no-color-diagnostics",
    }
    for i, arg in enumerate(args):
        if not arg.startswith("-") and arg.endswith((".o", ".lo", ".obj", ".bc", ".a", ".so")):
            prev = args[i - 1] if i else ""
            if (not prev.startswith("-") or prev in standalone or "=" in prev
                    or (prev.startswith("-l") and len(prev) > 2
                        and prev not in ("-library", "-library-path"))):
                files.append(arg)
        if arg in ("--version-script", "-version-script", "-T", "--script", "-script") and i + 1 < len(args):
            files.append(args[i + 1])
        elif arg.startswith(("--version-script=", "-version-script=", "--script=", "-script=")):
            files.append(arg.split("=", 1)[1])
        elif arg.startswith("-T") and len(arg) > 2 and not arg.startswith(("-Ttext", "-Tdata", "-Tbss")):
            files.append(arg[2:])
    return [f for f in files if f and os.path.isfile(os.path.join(cwd, f))]


def lld_mingw(args: list[str]) -> bool:
    # PE emulations select the MinGW driver, which rejects --dependency-file.
    emulations = ("i386pe", "i386pep", "thumb2pe", "arm64pe", "arm64ecpe", "arm64xpe")
    for pos, arg in enumerate(args):
        if arg == "--":
            break
        if arg == "-m" and pos + 1 < len(args):
            return args[pos + 1] in emulations
    return False


def mingw_operands(args: list[str], cwd: str) -> list[str]:
    # The driver can reject -l before calling the COFF linker. Preserve
    # explicit objects even when no reproducer was created in that case.
    files, dirs, names, objects = [], [], [], []
    it = iter(args)
    for a in it:
        if a in ("-o", "--output", "-m", "-e", "--out-implib"):
            next(it, None)
        elif a.startswith("-L"):
            dirs.append(a[2:] or next(it, ""))
        elif a.startswith("-l"):
            names.append(a[2:] or next(it, ""))
        elif not a.startswith("-") and a.lower().endswith((".obj", ".o", ".a", ".lib", ".def", ".bc", ".res", ".rc")):
            objects.append(a)
    # Bare startup objects often precede the -L paths containing them.
    for a in objects:
        for directory in ("", *dirs):
            candidate = os.path.join(directory, a)
            if os.path.isfile(os.path.join(cwd, candidate)):
                files.append(candidate)
                break
    # When a later -l fails, pre-existing libraries still affect the first
    # diagnostic. Keep candidates in the explicit -L directories only.
    for name in dict.fromkeys(names):
        candidates = ([name[1:]] if name.startswith(":") else [
            f"lib{name}.dll.a", f"{name}.dll.a", f"lib{name}.a", f"{name}.lib",
            f"lib{name}.lib", f"lib{name}.dll", f"{name}.dll"])
        for d in dirs:
            for leaf in candidates:
                f = os.path.join(d, leaf)
                if d and os.path.isfile(os.path.join(cwd, f)):
                    files.append(f)
    return files


def read_reproducer(tar: str) -> tuple[list[str], str]:
    import tarfile

    deps: list[str] = []
    try:
        with tarfile.open(tar) as tf:
            for index, member in enumerate(tf):
                if not member.isfile():
                    continue
                name = member.name
                _root, sep, rest = name.partition("/")
                if not sep or rest in ("response.txt", "version.txt"):
                    continue
                # Bald puts its command immediately after version.txt.
                if index == 2 and rest.lstrip("_") == "replay.txt":
                    version = tf.members[1]
                    if (version.name.endswith("/version.txt") and version.isfile()
                            and tf.extractfile(version).read(5) == b"bald "):
                        continue
                deps.append("/" + rest)
    except (OSError, tarfile.TarError):
        return [], "reproduce-failed"
    finally:
        try:
            os.unlink(tar)
        except OSError:
            pass
    return deps, "reproduce"


def dependency_request(args: list[str], flavor: str) -> str | None:
    """Return the last requested path, including CMake's split spelling.

    None means absent. Leave a missing argument for the linker to diagnose.
    """
    names = ("--dependency-file", "-dependency-file") if flavor == "bfd" else ("--dependency-file",)
    path = None
    rest = iter(args)
    for arg in rest:
        if arg == "--":
            break
        if arg.startswith(("--dependency-file", "-dependency-file")):
            key, eq, value = arg.partition("=")
            if key in names:
                path = value if eq else next(rest, "")
    return path


def dependency_stamp(path: str) -> tuple | None:
    try:
        st = os.stat(path)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode):
        return None
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


def failed_link_inputs(real: str, flavor: str, args: list[str], stamp: str) -> tuple[list[str], str]:
    """Inputs of a failed link, recovered by rerunning the linker.

    LLD writes its --reproduce archive as it reads files, so the archive is
    complete up to the failure and includes linker scripts. GNU ld only
    offers --trace, which lists object, archive and shared inputs.
    """
    tmpdir = os.path.join(RECORDS, "tmp")
    if flavor == "lld":
        tar = os.path.join(tmpdir, f"{stamp}.tar")
        subprocess.run([real] + args + [f"--reproduce={tar}"],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return read_reproducer(tar)
    out = subprocess.run([real] + args + ["--trace"], stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL)
    deps = []
    for line in out.stdout.decode("utf-8", "surrogateescape").splitlines():
        line = line.strip()
        if line.endswith(")") and "(" in line:
            line = line[: line.index("(")]  # archive(member)
        if line.startswith("/") or os.path.exists(line):
            deps.append(line)
    return deps, "trace"


def slot_driver(path: str) -> str:
    """Locate a saved driver even through Gentoo's versioned symlinks."""
    path = os.path.abspath(path)
    for _ in range(40):
        match = re.fullmatch(r"(/usr/lib/llvm/[0-9]+)/bin/lld", path)
        if match:
            return match.group(1) + "/corpus-bin/lld"
        if not os.path.islink(path):
            break
        path = os.path.normpath(os.path.join(os.path.dirname(path), os.readlink(path)))
    return "/usr/lib/llvm/23/corpus-bin/lld"


def describe_output(record: dict, cwd: str, digest: bool = True) -> None:
    path = os.path.join(cwd, record["output"])
    try:
        st = os.stat(path)
        if digest:
            record["output_sha256"] = file_digest(path, st)
        elif not os.path.isfile(path):
            return
        record["output_size"] = st.st_size
        record.update(elf_info(path))
    except OSError as e:
        record["output_error"] = e.strerror


def write_record(links_dir: str, stamp: str, record: dict) -> None:
    tmp = os.path.join(links_dir, f".{stamp}.json")
    with open(tmp, "w") as f:
        json.dump(record, f, separators=(",", ":"))
    os.replace(tmp, os.path.join(links_dir, f"{stamp}.json"))


def main() -> int:
    argv0 = os.path.basename(sys.argv[0])
    args = sys.argv[1:]
    mode = read_mode()
    if re.fullmatch(r"lld(?:-[0-9]+)?", argv0):
        driver = slot_driver(sys.argv[0])
        if not os.path.isfile(driver):
            raise SystemExit(f"{driver}: missing original LLD driver")
        if args[:2] != ["-flavor", "gnu"] or mode is None or not os.path.isdir(RECORDS):
            os.execv(driver, [sys.argv[0]] + args)
        # Keep the explicit selection in the recorded command. Both ld.lld
        # and Bald accept that selection when replaying this ELF link.
        flavor, real = real_linker("ld.lld", mode)
        # As for ld.lld from an added slot, use the campaign LLD for
        # active ELF links. Other flavors keep their original, slot-local
        # executable and arguments.
        if not mode.startswith("test-"):
            real = "/usr/lib/llvm/23/corpus-bin/lld"
            if not os.path.isfile(real):
                raise SystemExit(f"{real}: missing campaign LLD driver")
    else:
        flavor, real = real_linker(argv0, mode)
    if mode is None or not os.path.isdir(RECORDS):
        os.execv(real, [real] + args)

    # These print information and exit without linking.
    is_query = any(a in QUERY_FLAGS for a in args)
    if is_query:
        os.execv(real, [real] + args)

    outputs_only = os.path.exists(OUTPUTS_ONLY_FILE)
    cwd = os.getcwd()
    links_dir = os.path.join(RECORDS, "links")
    os.makedirs(links_dir, exist_ok=True)
    stamp = f"{time.time_ns()}-{os.getpid()}"
    depfile = os.path.join(RECORDS, "tmp", f"{stamp}.d")
    os.makedirs(os.path.dirname(depfile), exist_ok=True)

    # Capture response files before the linker runs (the driver deletes them).
    rsp_inputs = []
    for a in args:
        if a.startswith("@") and len(a) > 1:
            try:
                rsp_inputs.append(describe_input(a[1:], cwd))
            except Exception as e:  # never break the build
                rsp_inputs.append({"path": a[1:], "error": f"capture: {e}"})

    # Reuse a dependency file the build asked for (CMake does): adding ours
    # after it would win and the build's file would never be written.
    expanded_early = expand_args(args, cwd)
    own = dependency_request(expanded_early, flavor)
    extra = []
    mingw = flavor == "lld" and lld_mingw(expanded_early)
    if own is not None:
        # Never unlink a path owned by the build. A failed link may
        # deliberately leave an older rule in place.
        depfile = os.path.join(cwd, own)
        before = dependency_stamp(depfile)
    elif not mingw and not outputs_only:
        extra = [f"--dependency-file={depfile}"]
    # GCC LTO assembles during the link; an `.incbin` there reads a file no
    # dependency file names. as-capture records it (see as-capture.py).
    env, incbin_list = None, None
    if any("liblto_plugin" in p for p in plugin_paths(expanded_early)) and os.path.exists(AS_CAPTURE):
        incbin_list = os.path.join(RECORDS, "tmp", f"{stamp}.incbin")
        # lto-wrapper rebuilds the compiler command from COLLECT_GCC_OPTIONS;
        # -B outranks binutils' tool directory, where gcc finds `as`.
        env = {**os.environ, "CORPUS_INCBIN_LIST": incbin_list,
               "COLLECT_GCC_OPTIONS": assembler_options(os.environ.get("COLLECT_GCC_OPTIONS", ""))}
    reproduce = None
    if (mingw and own is None and not mode.startswith("test-") and not outputs_only and "LLD_REPRODUCE" not in os.environ
            and not any(a.startswith("--reproduce") for a in expanded_early)):
        reproduce = os.path.join(RECORDS, "tmp", f"{stamp}.tar")
        env = {**(env or os.environ), "LLD_REPRODUCE": reproduce}
    start = time.monotonic()
    proc = subprocess.run([real] + args + extra, stderr=subprocess.PIPE, env=env)
    elapsed = time.monotonic() - start
    sys.stderr.buffer.write(proc.stderr)
    sys.stderr.flush()

    record = {
        "argv0": argv0,
        "args": args,
        "cwd": cwd,
        "flavor": flavor,
        "mode": mode,
        "exit": proc.returncode,
        "seconds": round(elapsed, 4),
        "stderr": proc.stderr[:MAX_STDERR].decode("utf-8", "replace"),
        "response_files": rsp_inputs,
        "env": {
            k: os.environ[k]
            for k in ("CATEGORY", "PF", "EBUILD_PHASE", "LD_RUN_PATH", "LIBRARY_PATH", "LDEMULATION", "GNUTARGET",
                      # GCC LTO: lto-wrapper reruns the compiler from these.
                      "COLLECT_GCC", "COLLECT_GCC_OPTIONS", "COLLECT_LTO_WRAPPER",
                      "COMPILER_PATH", "GCC_EXEC_PREFIX", "OFFLOAD_TARGET_NAMES", "OFFLOAD_TARGET_DEFAULT")
            if k in os.environ
        },
    }
    if outputs_only:
        record["output"] = output_path(expand_args(args, cwd))
        if proc.returncode == 0:
            describe_output(record, cwd, digest=False)
        write_record(links_dir, stamp, record)
        return proc.returncode
    try:
        if own is not None:
            current = dependency_stamp(depfile)
            if current is None or current == before:
                raise OSError("no fresh dependency file")
        with open(depfile, encoding="utf-8", errors="surrogateescape") as f:
            deps = parse_depfile(f.read())
        if own is None:
            os.unlink(depfile)
        record["depfile"] = True
    except OSError:
        deps = []
        record["depfile"] = False
        if mingw:
            deps, how = read_reproducer(reproduce) if reproduce else ([], "operands")
            if not deps:
                deps = mingw_operands(expanded_early, cwd)
                how = "operands"
        else:
            if proc.returncode == 0:
                # A successful run that opened nothing (e.g. `ld -v`) is a query.
                return 0
            # A missing argument would consume a retry flag as its value.
            if own == "":
                how = "operands"
            else:
                deps, how = failed_link_inputs(real, flavor, args, stamp)
        record["inputs_from"] = how
    expanded = expand_args(args, cwd)
    inputs = []
    seen = set()
    queue = list(deps) + plugin_paths(expanded) + unlisted_file_args(expanded)
    if flavor == "bfd" and not record["depfile"]:
        queue += failed_gnu_operands(expanded, cwd)
    if incbin_list:
        try:
            with open(incbin_list) as f:
                queue += [line.rstrip("\n") for line in f if line.strip()]
            os.unlink(incbin_list)
        except OSError:
            pass
    if flavor == "bfd":
        queue += ld_so_conf_files()
    while queue:
        d = queue.pop(0)
        if d in seen:
            continue
        if ARCHIVE_NAME_REF.match(d) and not os.path.exists(d):
            # LLD's dependency file names thin archive members by their raw
            # long-name reference ("/159" padded); the members themselves are
            # added from the archive below.
            continue
        seen.add(d)
        dabs = d if os.path.isabs(d) else os.path.join(cwd, d)
        members = thin_archive_members(dabs)
        if members:
            queue.extend(members)
        try:
            inputs.append(describe_input(d, cwd))
        except Exception as e:
            inputs.append({"path": d, "error": f"capture: {e}"})
    record["inputs"] = inputs
    record["output"] = output_path(expanded)
    if proc.returncode == 0:
        describe_output(record, cwd)
    write_record(links_dir, stamp, record)
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
