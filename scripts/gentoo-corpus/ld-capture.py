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
            if nxt in " \t#\\":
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
    """ELF type and GNU build ID (if any) of a linker output."""
    try:
        with open(path, "rb") as f:
            data = f.read(64)
            if len(data) < 64 or data[:4] != b"\x7fELF":
                return {"output_kind": "non-elf"}
            if data[4] != 2 or data[5] != 1:
                return {"output_kind": "elf-other-class"}
            u16 = lambda o: int.from_bytes(data[o : o + 2], "little")  # noqa: E731
            u64 = lambda o: int.from_bytes(data[o : o + 8], "little")  # noqa: E731
            etype = u16(16)
            info: dict = {"output_kind": {1: "rel", 2: "exec", 3: "dyn"}.get(etype, f"type{etype}")}
            shoff, shentsize, shnum = u64(40), u16(58), u16(60)
            if not shoff or shentsize < 64 or shnum > 1 << 16:
                return info
            f.seek(shoff)
            sh = f.read(shentsize * shnum)
            for i in range(shnum):
                ent = sh[i * shentsize : (i + 1) * shentsize]
                if int.from_bytes(ent[4:8], "little") != 7:  # SHT_NOTE
                    continue
                off = int.from_bytes(ent[24:32], "little")
                size = int.from_bytes(ent[32:40], "little")
                if size > 1 << 20:
                    continue
                f.seek(off)
                notes = f.read(size)
                pos = 0
                while pos + 12 <= len(notes):
                    namesz = int.from_bytes(notes[pos : pos + 4], "little")
                    descsz = int.from_bytes(notes[pos + 4 : pos + 8], "little")
                    ntype = int.from_bytes(notes[pos + 8 : pos + 12], "little")
                    name_off = pos + 12
                    desc_off = name_off + ((namesz + 3) & ~3)
                    if ntype == 3 and notes[name_off : name_off + namesz] == b"GNU\0":
                        info["output_build_id"] = notes[desc_off : desc_off + descsz].hex()
                        return info
                    pos = desc_off + ((descsz + 3) & ~3)
            return info
    except OSError:
        return {}


def failed_link_inputs(real: str, flavor: str, args: list[str], stamp: str) -> tuple[list[str], str]:
    """Inputs of a failed link, recovered by rerunning the linker.

    LLD writes its --reproduce archive as it reads files, so the archive is
    complete up to the failure and includes linker scripts. GNU ld only
    offers --trace, which lists object, archive and shared inputs.
    """
    import tarfile

    tmpdir = os.path.join(RECORDS, "tmp")
    if flavor == "lld":
        tar = os.path.join(tmpdir, f"{stamp}.tar")
        subprocess.run([real] + args + [f"--reproduce={tar}"],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        deps: list[str] = []
        try:
            with tarfile.open(tar) as tf:
                for name in tf.getnames():
                    _root, sep, rest = name.partition("/")
                    if not sep or rest in ("response.txt", "version.txt"):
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


def main() -> int:
    argv0 = os.path.basename(sys.argv[0])
    args = sys.argv[1:]
    mode = read_mode()
    flavor, real = real_linker(argv0, mode)
    if mode is None or not os.path.isdir(RECORDS):
        os.execv(real, [real] + args)

    # These print information and exit without linking.
    is_query = any(a in QUERY_FLAGS for a in args)
    if is_query:
        os.execv(real, [real] + args)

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
    own = [a.split("=", 1)[1] for a in expanded_early if a.startswith("--dependency-file=")]
    extra = []
    if own:
        depfile = own[-1] if os.path.isabs(own[-1]) else os.path.join(cwd, own[-1])
        keep_depfile = True
        # A stale file from an earlier run must not pass for this link's.
        try:
            os.unlink(depfile)
        except OSError:
            pass
    else:
        extra = [f"--dependency-file={depfile}"]
        keep_depfile = False
    # GCC LTO assembles during the link; an `.incbin` there reads a file no
    # dependency file names. as-capture records it (see as-capture.py).
    env, incbin_list = None, None
    if any("liblto_plugin" in p for p in plugin_paths(expanded_early)) and os.path.exists(AS_CAPTURE):
        incbin_list = os.path.join(RECORDS, "tmp", f"{stamp}.incbin")
        # lto-wrapper rebuilds the compiler command from COLLECT_GCC_OPTIONS;
        # -B outranks binutils' tool directory, where gcc finds `as`.
        env = {**os.environ, "CORPUS_INCBIN_LIST": incbin_list,
               "COLLECT_GCC_OPTIONS": (os.environ.get("COLLECT_GCC_OPTIONS", "") +
                                       f" '-B' '{os.path.dirname(AS_CAPTURE)}/'").lstrip()}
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
                      "COLLECT_GCC", "COLLECT_GCC_OPTIONS", "COLLECT_LTO_WRAPPER")
            if k in os.environ
        },
    }
    try:
        with open(depfile, encoding="utf-8", errors="surrogateescape") as f:
            deps = parse_depfile(f.read())
        if not keep_depfile:
            os.unlink(depfile)
        record["depfile"] = True
    except OSError:
        deps = []
        record["depfile"] = False
        if proc.returncode == 0:
            # A successful run that opened nothing (e.g. `ld -v`) is a query.
            return 0
        # Failed links write no dependency file. Rerun to list what the
        # linker read before failing.
        deps, how = failed_link_inputs(real, flavor, args, stamp)
        record["inputs_from"] = how
    expanded = expand_args(args, cwd)
    inputs = []
    seen = set()
    queue = list(deps) + plugin_paths(expanded) + unlisted_file_args(expanded)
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
    out = output_path(expanded)
    record["output"] = out
    if proc.returncode == 0:
        opath = out if os.path.isabs(out) else os.path.join(cwd, out)
        try:
            st = os.stat(opath)
            record["output_sha256"] = file_digest(opath, st)
            record["output_size"] = st.st_size
            record.update(elf_info(opath))
        except OSError as e:
            record["output_error"] = e.strerror
    tmp = os.path.join(links_dir, f".{stamp}.json")
    with open(tmp, "w") as f:
        json.dump(record, f, separators=(",", ":"))
    os.replace(tmp, os.path.join(links_dir, f"{stamp}.json"))
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
