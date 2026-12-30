#!/usr/bin/env python3
"""Replay captured Gentoo corpus links in an empty sandbox.

Each case is restored into a fresh directory containing only its recorded
inputs, at their original absolute paths, and the original working directory.
The linker runs under bubblewrap with no network and no host files, so a
missing input fails the link instead of silently resolving on the host.

    replay.py --store STORE --linker ref --compare-bytes RECORD.json|DIR...
    replay.py --store STORE --linker /path/to/bald --argv0 ld.lld RECORD.json...

`ref` runs each record's pinned reference linker (LLD or GNU ld) from the
corpus base root; `ref-lld` and `ref-bfd` force one. Any other value is a host binary that is bundled with its shared
libraries. A reference replay must reproduce the recorded exit status and, on
success, the exact output bytes.

GCC LTO: a link by any linker but the reference LLD (which ignores -plugin) that loads GCC's
liblto_plugin.so, carries the driver's COLLECT_* variables and has an input
holding GCC LTO sections runs GCC again: the plugin starts lto-wrapper, which
runs the driver named by COLLECT_GCC, lto1, the assembler and make. Those
programs and their libraries are bound read-only from --base (the corpus
base root; the dataset publishes it, see fetch-case.py --base-root) at their
original paths, one file at a time and only where the case restored none;
lto-wrapper gets TMPDIR=/tmp. Each result's `gcc_lto` is "ran" when the
plugin compiled LTO code, "unused" when it loaded but claimed nothing, and
"unavailable" (with `gcc_lto_problem`) when the toolchain was needed but
--base could not provide it. Other records replay exactly as before.

For LLVM IR, --llvm-plugin PATH adds a trusted, host-compatible LLVMgold.so
and its dependencies to the test linker's bundle. Reference LLD brings its
own LLVM. This path is an operator setting and never comes from the record.
"""

from __future__ import annotations

import argparse
import filecmp
import hashlib
import json
import mmap
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

try:
    import zstandard
except ImportError:  # slower: one zstd process per input
    zstandard = None

REFERENCE = {
    "ref-lld": ("/usr/lib/llvm/23/bin/ld.lld", "ld.lld"),
    "ref-bfd": ("/usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd", "ld.bfd"),
}


def has_interp(path: Path) -> bool:
    """True if the ELF file requests a program interpreter (is dynamic)."""
    with open(path, "rb") as f:
        hdr = f.read(64)
        phoff = int.from_bytes(hdr[32:40], "little")
        phentsize = int.from_bytes(hdr[54:56], "little")
        phnum = int.from_bytes(hdr[56:58], "little")
        f.seek(phoff)
        ph = f.read(phentsize * phnum)
    return any(int.from_bytes(ph[i * phentsize : i * phentsize + 4], "little") == 3
               for i in range(phnum))


def bundle_tool(binary: Path, sysroot: Path | None, dest: Path, argv0: str) -> list[str]:
    """Copy `binary` (named argv0) and, if dynamic, its loader and libraries.

    Returns the command prefix inside the sandbox at /corpus-tool. Dynamic
    tools use their bundled loader and libraries, never the restored case
    files.
    """
    (dest / "lib").mkdir(parents=True, exist_ok=True)
    (dest / "bin").mkdir(exist_ok=True)
    host = (lambda p: sysroot / str(p).lstrip("/")) if sysroot is not None else (lambda p: Path(os.path.realpath(p)))
    src = host(binary)
    shutil.copy2(src, dest / "bin" / argv0)
    prog = f"/corpus-tool/bin/{argv0}"
    if not has_interp(src):
        return [prog]
    script = 'for f in $(ldd "$1" | grep -o "/[^ ]*"); do echo "$f $(readlink -f "$f")"; done'
    cmd = ["sh", "-c", script, "sh", str(binary)]
    if sysroot is not None:
        # chroot, not nspawn: nspawn locks the tree and builds may be using it.
        cmd = ["chroot", str(sysroot)] + cmd
    lines = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout.split("\n")
    loader = None
    for line in lines:
        parts = line.split()
        if len(parts) != 2:
            continue
        named, real = parts
        name = os.path.basename(named)
        shutil.copy2(host(real), dest / "lib" / name)
        if "ld-linux" in name:
            loader = name
    if loader is None:
        raise SystemExit(f"no dynamic loader found for {binary}")
    # Point the copy at the bundled loader; LD_LIBRARY_PATH (set in the
    # sandbox) finds the bundled libraries. The tool then runs as itself, so
    # argv and /proc/self/cmdline match a normal invocation. GCC LTO replays
    # set LD_LIBRARY_PATH to $ORIGIN/.corpus-tool-lib instead: the plugin's
    # lto-wrapper, the driver, lto1 and as inherit it, and must load the base
    # root's libraries, not the bundle's (an RPATH would do, but patchelf
    # breaks some binaries' program headers when it adds one).
    os.symlink("../lib", dest / "bin" / ".corpus-tool-lib")
    subprocess.run(["patchelf", "--set-interpreter", f"/corpus-tool/lib/{loader}",
                    str(dest / "bin" / argv0)], check=True)
    return [prog]


def plugin_files(plugin: Path) -> dict[str, Path]:
    """Resolve the trusted LLVM plugin once, alongside the host linker."""
    plugin = plugin.absolute()
    search = str(plugin.parent)
    if extra := os.environ.get("LD_LIBRARY_PATH"):
        search += ":" + extra
    lines = subprocess.check_output(["ldd", str(plugin)], text=True,
                                    env=dict(os.environ, LD_LIBRARY_PATH=search, LC_ALL="C"))
    libraries = {"LLVMgold.so": plugin}
    for line in lines.splitlines():
        if "=>" not in line:
            continue
        match = re.fullmatch(r"\s*([^\s/]+)\s+=>\s+(/.+?)\s+\(0x[0-9a-fA-F]+\)\s*", line)
        if not match:
            raise RuntimeError(f"unresolved LLVM plugin dependency: {line.strip()}")
        name, path = match.groups()
        if name in (".", "..") or name in libraries:
            raise RuntimeError(f"unexpected LLVM plugin dependency: {name}")
        libraries[name] = Path(path)
    return libraries


def bundle_plugin(libraries: dict[str, Path], dest: Path) -> None:
    for name, src in libraries.items():
        out = dest / name
        if not out.exists():
            shutil.copy2(src, out)
        elif not filecmp.cmp(src, out, shallow=False):
            raise RuntimeError(f"linker and LLVM plugin need different versions of {name}")


def base_root_links(base: Path) -> list[dict]:
    """Top-level and /usr-level symlinks of the build root (merged-usr layout).

    Paths such as /lib/../lib64/crti.o go through these links, but a linker's
    file lists name them only after lexical normalization, so they are part of
    the environment rather than of any one case.
    """
    links = []
    for parent in (base, base / "usr"):
        if not parent.is_dir():
            continue
        for entry in sorted(parent.iterdir()):
            if entry.is_symlink():
                links.append({"link": "/" + str(entry.relative_to(base)), "target": os.readlink(entry)})
    return links


def record_args(record: dict, root: Path) -> list[str]:
    """The record's arguments followed by the words of its restored response
    files (order is not kept; callers look for options and paths)."""
    cwd = record["cwd"]
    args = list(record.get("args", []))
    for rsp in record.get("response_files", []):
        rp = root / rsp.get("real", rsp["path"] if rsp["path"].startswith("/")
                            else os.path.join(cwd, rsp["path"])).lstrip("/")
        try:
            args += shlex.split(rp.read_text(errors="surrogateescape"))
        except (OSError, ValueError):
            pass
    return args


def unpack(blob: Path, dest: Path) -> bool:
    with open(dest, "wb") as out:
        if zstandard is None:
            return subprocess.run(["zstd", "-q", "-d", "-c", str(blob)], stdout=out).returncode == 0
        try:
            with open(blob, "rb") as f:
                zstandard.ZstdDecompressor().copy_stream(f, out)
        except (OSError, zstandard.ZstdError):
            return False
    return True


def restore(record: dict, store: Path, root: Path, root_links: list[dict] = ()) -> list[str]:
    """Materialize a case's inputs under root. Returns problems found.

    Regular files go to their resolved paths first (these contain no
    symlinks), then the recorded symlinks are added in resolution order, so
    directory links such as /lib64 -> usr/lib64 point at existing trees.
    """
    problems = []
    cwd = record["cwd"]
    inputs = record.get("inputs", []) + record.get("response_files", [])
    links: list[dict] = list(record.get("root_symlinks") or root_links)
    for inp in inputs:
        if "sha256" not in inp:
            # /dev/null (a probe linking an empty input) is the sandbox's own.
            if inp.get("path") == "/dev/null" or inp.get("real") == "/dev/null":
                continue
            problems.append(f"missing input {inp.get('path')}: {inp.get('error')}")
            continue
        path = inp["path"]
        abspath = path if path.startswith("/") else os.path.normpath(os.path.join(cwd, path))
        links.extend(inp.get("symlinks", []))
        fp = root / inp.get("real", abspath).lstrip("/")
        if fp.exists():
            continue
        fp.parent.mkdir(parents=True, exist_ok=True)
        blob = store / inp["sha256"][:2] / (inp["sha256"] + ".zst")
        if not unpack(blob, fp):
            problems.append(f"store object missing or corrupt: {inp['sha256']}")
    for link in links:
        lp = root / link["link"].lstrip("/")
        if lp.is_symlink():
            continue
        lp.parent.mkdir(parents=True, exist_ok=True)
        if lp.exists():
            problems.append(f"symlink {link['link']} shadowed by a real path")
            continue
        os.symlink(link["target"], lp)
    # A directory link whose target holds no captured file (e.g. /lib ->
    # usr/lib, used only as "/lib/../lib64") still needs its target to exist.
    for link in links:
        lp = root / link["link"].lstrip("/")
        target = link["target"]
        dest = (root / target.lstrip("/")) if target.startswith("/") else lp.parent / target
        # A target that is itself a link (a chain such as clisp's
        # full/x.o -> base/x.o -> x/x.o) is not a missing directory.
        if lp.is_symlink() and not lp.exists() and not dest.exists() and not dest.is_symlink():
            try:
                dest.mkdir(parents=True, exist_ok=True)
            except OSError as e:
                problems.append(f"cannot create link target {target}: {e}")
    # Files the linker writes besides the output, and directories a path
    # argument walks through before "..", must exist (CMake passes
    # --dependency-file=DIR/link.d; version scripts arrive as a/b/../../x.map).
    # Paths inside response files need the same directories.
    args = record_args(record, root)
    for i, a in enumerate(args):
        value = a.split("=", 1)[1] if a.startswith("-") and "=" in a else a
        if a.startswith("-L") and "=" not in a:
            # -Ldir: a search directory the linker walks through ".." in.
            value = a[2:] or (args[i + 1] if i + 1 < len(args) else "")
        if a in ("-Map", "--Map", "--dependency-file") and i + 1 < len(args):
            value = args[i + 1]
        if a.startswith(("--dependency-file=", "-Map=", "--Map=")) or (
                i and args[i - 1] in ("-Map", "--Map", "--dependency-file")):
            dp = value if value.startswith("/") else os.path.join(cwd, value)
            (root / os.path.dirname(dp).lstrip("/")).mkdir(parents=True, exist_ok=True)
        if "/.." in value:
            path = value if value.startswith("/") else os.path.join(cwd, value)
            parts = path.split("/")
            for j, part in enumerate(parts):
                if part == ".." and j > 1:
                    prefix = "/".join(parts[:j])
                    target = root / prefix.lstrip("/")
                    if not target.exists() and not target.is_symlink():
                        try:
                            target.mkdir(parents=True, exist_ok=True)
                        except OSError:
                            pass
    # The working directory and output directory may be under a symlink.
    for d in (cwd, os.path.dirname(record.get("output", "a.out")) or "."):
        dp = d if d.startswith("/") else os.path.join(cwd, d)
        target = root / dp.lstrip("/")
        if not target.exists():
            try:
                make_dir_in(root, dp)
            except OSError as e:
                problems.append(f"cannot create directory {dp}: {e}")
    return problems


def make_dir_in(root: Path, path: str) -> None:
    """mkdir -p of an absolute build-root path inside root, following the
    restored symlinks on the way (bsd-games' .o -> temp/make/bsdgames, whose
    target no captured file needed) and creating their missing targets."""
    pending = [c for c in path.split("/") if c]
    cur = root
    hops = 0
    while pending:
        comp = pending.pop(0)
        if comp == "..":
            cur = cur.parent if cur != root else root
            continue
        nxt = cur / comp
        if nxt.is_symlink():
            hops += 1
            if hops > 40:
                raise OSError(f"too many links under {path}")
            t = os.readlink(nxt)
            pending = [c for c in t.split("/") if c] + pending
            if t.startswith("/"):
                cur = root
            continue
        if not nxt.exists():
            nxt.mkdir()
        cur = nxt


def restore_ld_so_conf(record: dict, base: Path, root: Path) -> None:
    """GNU ld finds shared inputs' DT_NEEDED libraries through
    /etc/ld.so.conf. Records captured before ld-capture.py recorded it get
    the base root's copy (a job root's dependencies can add directories, which
    a reference replay then shows as an exit mismatch)."""
    if record.get("flavor") != "bfd" or not base.is_dir():
        return
    if any(i.get("path") == "/etc/ld.so.conf" for i in record.get("inputs", [])):
        return
    conf = [base / "etc/ld.so.conf", *sorted((base / "etc/ld.so.conf.d").glob("*.conf"))]
    for src in conf:
        dest = root / str(src.relative_to(base))
        if src.is_file() and not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)


# GCC LTO. GNU ld, and Bald in GNU mode, load GCC's liblto_plugin.so (the
# driver passes it to nearly every link). When an input holds GCC LTO IR, the
# plugin runs lto-wrapper, which runs the driver named by COLLECT_GCC with
# COLLECT_GCC_OPTIONS, and the driver runs lto1 and the assembler for each
# partition (through make for -flto=N or auto). Those programs and their
# libraries come from the base root, read-only, at their original paths.
GCC_LTO_ENV = ("COLLECT_GCC", "COLLECT_GCC_OPTIONS", "COLLECT_LTO_WRAPPER")
# Older records lack these fields. An explicit offload target and the
# compiler's default can share linker argv but have different semantics
# when the target compiler is missing.
GCC_LTO_OPTIONAL = ("COMPILER_PATH", "GCC_EXEC_PREFIX", "LIBRARY_PATH", "OFFLOAD_TARGET_NAMES", "OFFLOAD_TARGET_DEFAULT")
DRIVER_DIRS = ("/usr/local/bin", "/usr/bin", "/bin")


def gcc_lto_plugin(args: list[str]) -> str | None:
    """The path of GCC's LTO plugin if the arguments load it."""
    for i, a in enumerate(args):
        if a in ("-plugin", "--plugin") and i + 1 < len(args):
            path = args[i + 1]
        elif a.startswith(("-plugin=", "--plugin=")):
            path = a.split("=", 1)[1]
        else:
            continue
        if os.path.basename(path).startswith("liblto_plugin"):
            return path
    return None


def resolve_in(base: Path, path: str) -> tuple[str, list[tuple[str, str]], list[str]]:
    """Resolve an absolute path inside base as the kernel would ("..": the
    resolved parent). Returns the real path, the symlinks met (link, target)
    and the real directories walked through."""
    links: list[tuple[str, str]] = []
    dirs: list[str] = []
    pending = [c for c in path.split("/") if c]
    cur = "/"
    hops = 0
    while pending:
        comp = pending.pop(0)
        if comp == ".":
            continue
        if comp == "..":
            cur = os.path.dirname(cur)
            continue
        cand = os.path.join(cur, comp)
        host = base / cand.lstrip("/")
        if host.is_symlink():
            hops += 1
            if hops > 40:
                raise OSError(f"too many symlinks resolving {path}")
            target = os.readlink(host)
            links.append((cand, target))
            if target.startswith("/"):
                cur = "/"
            pending = [c for c in target.split("/") if c] + pending
            continue
        if pending:
            dirs.append(cand)
        cur = cand
    return cur, links, dirs


class GccToolchain:
    """The base root's files a GCC LTO link runs, resolved once per driver."""

    def __init__(self, base: Path, plugin: str, env: dict[str, str]):
        self.base = base
        self.files: list[str] = []
        self.links: list[tuple[str, str]] = []
        self.dirs: list[str] = []
        self.error = ""
        gcc_bins = sorted("/" + str(d.relative_to(base)) for d in base.glob("usr/*/gcc-bin/*") if d.is_dir())
        self.path = ":".join([*DRIVER_DIRS, *gcc_bins])
        driver = env["COLLECT_GCC"]
        if "/" not in driver:
            found = [d for d in self.path.split(":") if os.path.lexists(base / d.lstrip("/") / driver)]
            if not found:
                self.error = f"GCC driver {driver} not in the base root"
                return
            driver = os.path.join(found[0], driver)
        wrapper = env["COLLECT_LTO_WRAPPER"]
        # The programs the driver runs and every library they need, found
        # inside the base root without its ld.so.cache (the sandbox has none,
        # so a library found only through the cache would not load there).
        script = r"""
drv=$1; shift
lto1=$("$drv" -print-prog-name=lto1); as=$("$drv" -print-prog-name=as)
# An in-tree driver needs -B for its lto1. The first remaining argument
# is the recorded wrapper. Look beside it before trying the assembler
# from the same PATH as the driver.
if [ "$lto1" = lto1 ] && [ -x "${1%/*}/lto1" ]; then
  lto1="${1%/*}/lto1"
  if [ "$as" = as ]; then as=$(command -v as); fi
fi
# make runs the partitions for -flto=N and auto. Bald hands the plugin a
# /bin/sh proxy for lto-wrapper that may also run mkdir, ln, cp and cat.
extra=$(for p in make sh mkdir ln cp cat; do command -v $p; done)
for f in "$drv" "$lto1" "$as" $extra "$@"; do
  echo "prog $f"
  ldd "$f" 2>&1 | while read -r a b c d; do
    case "$a $b $c" in
      *"not found"*) echo "missing $a ($f)";;
      *" => /"*) echo "lib $c";;
      /*) echo "lib $a";;
    esac
  done
done
"""
        hide_cache = ["--ro-bind", "/dev/null", "/etc/ld.so.cache"] if (base / "etc/ld.so.cache").exists() else []
        proc = subprocess.run(
            ["bwrap", "--unshare-all", "--die-with-parent", "--ro-bind", str(base), "/", *hide_cache,
             "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--clearenv", "--setenv", "PATH", self.path,
             "--setenv", "LC_ALL", "C", "sh", "-c", script, "sh", driver, wrapper, plugin],
            capture_output=True, text=True)
        paths = []
        for line in proc.stdout.splitlines():
            kind, _, value = line.partition(" ")
            if kind == "missing":
                self.error = f"base root lacks library {value}"
                return
            if kind in ("prog", "lib"):
                if not value.startswith("/"):
                    self.error = f"GCC LTO program {value} not found in the base root"
                    return
                paths.append(value)
        if proc.returncode != 0 or not paths:
            self.error = f"cannot resolve the GCC LTO toolchain: {proc.stderr.strip()[:300]}"
            return
        for p in dict.fromkeys(paths):
            real, links, dirs = resolve_in(base, p)
            if not (base / real.lstrip("/")).is_file():
                self.error = f"{p} is not a file in the base root"
                return
            self.files.append(real)
            self.links += [l for l in links if l not in self.links]
            self.dirs += [d for d in dirs if d not in self.dirs]
        self.files = list(dict.fromkeys(self.files))

    @staticmethod
    def safe(root: Path, path: str) -> Path | None:
        """root/path if the root has no symlink along it: the case's own
        links (possibly absolute) must not redirect a write to the host."""
        parts = [c for c in os.path.normpath(path).split("/") if c]
        for i in range(1, len(parts)):
            if (root / "/".join(parts[:i])).is_symlink():
                return None
        return root / "/".join(parts)

    def install(self, root: Path) -> list[str]:
        """Add the toolchain to a restored root; returns bwrap arguments
        binding each file the root lacks. Files the case restored are left
        alone, and only single files are bound, never a directory that could
        hide restored inputs."""

        def inside(path: str) -> Path | None:
            return self.safe(root, path)

        for d in self.dirs:
            rd = inside(d)
            if rd is not None and not os.path.lexists(rd):
                rd.mkdir(parents=True, exist_ok=True)
        for link, target in self.links:
            lp = inside(link)
            if lp is not None and not os.path.lexists(lp):
                lp.parent.mkdir(parents=True, exist_ok=True)
                os.symlink(target, lp)
        binds = []
        for f in self.files:
            fp = inside(f)
            if fp is None:
                continue
            if os.path.lexists(fp):
                # Restored inputs are written without execute permission,
                # but the case's copy of the loader or a library may now run.
                if fp.is_file() and not fp.is_symlink():
                    fp.chmod(fp.stat().st_mode | ((self.base / f.lstrip("/")).stat().st_mode & 0o111))
                continue
            fp.parent.mkdir(parents=True, exist_ok=True)
            fp.touch()
            binds += ["--ro-bind", str(self.base / f.lstrip("/")), f]
        return binds


def has_gcc_lto_ir(record: dict, root: Path) -> bool:
    """True if a restored relocatable object or archive holds GCC LTO
    sections (.gnu.lto_* or .gnu.offload_lto_*), which the plugin can claim. Other
    plugin links do not run lto-wrapper and are replayed as before."""
    cwd = record["cwd"]
    for inp in record.get("inputs", []):
        known = _lto_ir.get(inp.get("sha256"))
        if known is not None:
            if known:
                return True
            continue
        path = inp["path"] if inp["path"].startswith("/") else os.path.normpath(os.path.join(cwd, inp["path"]))
        found = False
        try:
            with open(root / inp.get("real", path).lstrip("/"), "rb") as f:
                head = f.read(18)
                rel = head[:4] == b"\x7fELF" and len(head) == 18 and int.from_bytes(head[16:18], "little") == 1
                if rel or head[:8] == b"!<arch>\n":
                    with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
                        found = m.find(b".gnu.lto_") != -1 or m.find(b".gnu.offload_lto_") != -1
        except (OSError, ValueError):
            pass
        # Keyed by content: libgcc.a and friends are scanned once per run.
        if "sha256" in inp:
            _lto_ir[inp["sha256"]] = found
        if found:
            return True
    return False


_lto_ir: dict[str, bool] = {}


_toolchains: dict[tuple, GccToolchain] = {}
_toolchains_lock = threading.Lock()


def restore_gcc_dump_dir(root: Path, cwd: str, options: str) -> None:
    """Recreate the parent of GCC's dump prefix under the replay root."""
    if "-dumpdir" not in options:
        return
    words = shlex.split(options)
    for i in range(len(words) - 2, -1, -1):
        if words[i] == "-dumpdir":
            parent = os.path.dirname(words[i + 1])
            if parent:
                make_dir_in(root, os.path.join(cwd, parent))
            return


def gcc_lto_sandbox(base: Path, record: dict, args: list[str], root: Path) -> dict | None:
    """For a record that loads GCC's LTO plugin and carries the driver's
    COLLECT_* variables, install the base root's GCC LTO toolchain in root.
    Returns None for other records, else {"binds", "env": bwrap arguments,
    "resolutions": the plugin's resolution files, "problem": why the
    toolchain could not be provided, or ""}."""
    plugin = gcc_lto_plugin(args)
    env = record.get("env") or {}
    if plugin is None or not all(k in env for k in GCC_LTO_ENV):
        return None
    # The plugin writes its resolution file next to the driver's temporaries
    # (Portage's T directory), which the case does not otherwise create. It
    # writes it only when it claimed an input, so the file existing after the
    # link shows that the link ran GCC's LTO.
    resolutions = []
    for a in args:
        if a.startswith("-plugin-opt=-fresolution="):
            res = os.path.normpath(os.path.join(record["cwd"], a.split("=", 2)[2]))
            dest = GccToolchain.safe(root, os.path.dirname(res))
            if dest is not None:
                dest.mkdir(parents=True, exist_ok=True)
                resolutions.append(res)
    found = {"binds": [], "env": [], "resolutions": resolutions, "problem": ""}
    if not has_gcc_lto_ir(record, root):
        return found
    if not (base / "usr").is_dir():
        found["problem"] = f"no base root at {base}"
        return found
    key = (str(base), plugin, env["COLLECT_GCC"], env["COLLECT_LTO_WRAPPER"])
    with _toolchains_lock:
        tc = _toolchains.get(key)
        if tc is None:
            tc = _toolchains[key] = GccToolchain(base, plugin, env)
    if tc.error:
        found["problem"] = tc.error
        return found
    # A successful LTO compile can write -fdump-* files into a
    # pre-existing directory that contains no recorded inputs. Leave
    # failed captures alone in case the missing directory was the cause.
    if record.get("exit") == 0:
        try:
            restore_gcc_dump_dir(root, record["cwd"], env["COLLECT_GCC_OPTIONS"])
        except (OSError, ValueError) as e:
            found["problem"] = f"cannot restore GCC dump directory: {e}"
            return found
    found["binds"] = tc.install(root)
    envargs = [arg for k in (*GCC_LTO_ENV, *GCC_LTO_OPTIONAL) if k in env
               for arg in ("--setenv", k, env[k])]
    # $ORIGIN: only the bundled linker (in /corpus-tool/bin) finds the
    # bundle's libraries; programs it starts load the base root's.
    envargs += ["--setenv", "LD_LIBRARY_PATH", "$ORIGIN/.corpus-tool-lib", "--setenv", "TMPDIR", "/tmp",
                "--setenv", "PATH", "/corpus-tool/bin:" + tc.path]
    found["env"] = envargs
    return found


# Recorded variables the linkers read: GNU ld (and Bald) take LD_RUN_PATH as
# the output's run path when no -rpath is given.
LINKER_ENV = ("LD_RUN_PATH", "LDEMULATION", "GNUTARGET")


def linker_env(record: dict) -> list[str]:
    env = record.get("env") or {}
    return [arg for k in LINKER_ENV if k in env for arg in ("--setenv", k, env[k])]


def first_error(text: str) -> str:
    """First error line, without the linker name prefix."""
    for line in text.splitlines():
        m = re.search(r"error(\[[^\]]*\])?:", line)
        if m:
            return line[m.end():].strip()
    if not text.strip():
        return ""
    # GNU ld diagnostics often carry no "error:" tag; drop the program path.
    return re.sub(r"^\S*?ld(\.\w+)?: ?", "", text.strip().splitlines()[0])


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


# bwrap refuses more than 9000 arguments in all (sci-libs/libint links one
# with more); such a link gets its arguments from a response file instead.
MAX_DIRECT_ARGS = 8000


def rsp_quote(arg: str) -> str:
    """Quote one word for libiberty's buildargv (GNU ld, LLD and Bald on Unix)."""
    return re.sub(r"([\\'\"\s])", r"\\\1", arg) if arg else "''"


def linker_args(record: dict, root: Path) -> list[str]:
    words = record["args"]
    if len(words) <= MAX_DIRECT_ARGS:
        return words
    rsp = root / "tmp/corpus-replay-args.rsp"
    rsp.write_text("\n".join(rsp_quote(w) for w in words) + "\n", errors="surrogateescape")
    return ["@/tmp/corpus-replay-args.rsp"]


def replay_one(args, tool: Path, prefix: list[str], rec_path: Path) -> dict:
    return replay_record(args, tool, prefix, json.loads(rec_path.read_text()), str(rec_path))


def replay_record(args, tool: Path, prefix: list[str], record: dict, name: str) -> dict:
    result = {"record": name, "reference_exit": record["exit"]}
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        root = Path(tmp) / "root"
        root.mkdir()
        problems = restore(record, args.store, root, args.root_links)
        # Every build root has a /tmp (Bald stages special outputs such as
        # /dev/null there); captured inputs under /tmp stay visible.
        (root / "tmp").mkdir(exist_ok=True)
        restore_ld_so_conf(record, args.base, root)
        if problems:
            result["status"] = "incomplete"
            result["problems"] = problems[:10]
            return result
        # The reference LLD ignores -plugin. GNU ld loads it; so does Bald
        # in GNU mode, and in ld.lld mode for slim GCC IR.
        real_lld = args.linker in ("ref", "ref-lld") and "lld" in os.path.basename(prefix[0])
        lto = None if real_lld else gcc_lto_sandbox(args.base, record, record_args(record, root), root)
        lto_binds = lto["binds"] if lto else []
        env = (lto or {}).get("env") or [
            "--setenv", "LD_LIBRARY_PATH", "/corpus-tool/lib", "--setenv", "PATH", "/corpus-tool/bin"]
        if getattr(args, "llvm_plugin", None):
            env = [*env, "--setenv", "BALD_LLVM_PLUGIN", "/corpus-tool/lib/LLVMgold.so"]
        cmd = [
            "bwrap", "--unshare-all", *(["--share-net"] if getattr(args, "offline", False) else []),
            "--die-with-parent", "--new-session",
            "--bind", str(root), "/", "--ro-bind", str(tool), "/corpus-tool", *lto_binds,
            "--dev", "/dev", "--dir" if getattr(args, "empty_proc", False) else "--proc", "/proc",
            "--chdir", record["cwd"],
            "--clearenv", *env, "--setenv", "LC_ALL", "C",
            *linker_env(record), *prefix, *linker_args(record, root),
        ]
        start = time.monotonic()
        try:
            proc = subprocess.run(cmd, capture_output=True, timeout=args.timeout)
        except subprocess.TimeoutExpired:
            result["status"] = "timeout"
            return result
        result["seconds"] = round(time.monotonic() - start, 4)
        if lto:
            # "ran": GCC's LTO ran, so the case needs the base root's toolchain.
            # Without the toolchain a linker may give up before the plugin
            # writes the file (Bald checks for lto-wrapper first).
            ran = any(os.path.lexists(root / r.lstrip("/")) for r in lto["resolutions"])
            # A linker run as ld.lld drops the driver's -fresolution=, so
            # there "ran" means it linked with the toolchain bound in.
            if record.get("flavor") == "lld" and lto["binds"] and proc.returncode == 0:
                ran = True
            result["gcc_lto"] = "ran" if ran else "unavailable" if lto["problem"] else "unused"
            if lto["problem"]:
                result["gcc_lto_problem"] = lto["problem"]
        result["exit"] = proc.returncode
        full_stderr = proc.stderr.decode("utf-8", "replace")
        result["stderr"] = full_stderr[:2000]
        out = record.get("output", "a.out")
        # Through the restored links, as the linker wrote it (bsd-games' .o).
        op = root / resolve_in(root, out if out.startswith("/") else os.path.join(record["cwd"], out))[0].lstrip("/")
        mismatch = (proc.returncode == 0) != (record["exit"] == 0)
        # Keep the new output for investigation when a failed link succeeds.
        if mismatch and (proc.returncode != 0 or out == "/dev/null" or not op.is_file()):
            result["status"] = "exit-mismatch"
        elif proc.returncode != 0:
            ref = first_error(record.get("stderr", ""))
            got = first_error(full_stderr)
            result["status"] = "same-failure" if ref == got else "different-failure"
        elif out == "/dev/null":
            # A probe that discards its output: success is all there is.
            result["status"] = "identical" if args.compare_bytes else "linked"
        elif not op.exists():
            result["status"] = "no-output"
        else:
            digest = sha256(op)
            result["output_sha256"] = digest
            if mismatch:
                result["status"] = "exit-mismatch"
            elif args.compare_bytes and not record.get("output_sha256"):
                result["status"] = "no-reference-output"
            elif args.compare_bytes:
                result["status"] = "identical" if digest == record.get("output_sha256") else "differs"
            else:
                result["status"] = "linked"
            if args.keep_outputs:
                kept = args.keep_outputs / (Path(name).stem + ".out")
                shutil.copyfile(op, kept)
                result["kept"] = str(kept)
    return result


def prepare_tools(args) -> dict[str, tuple[Path, list[str]]]:
    """Bundle args.linker once; returns its (directory, command) per linker flavor."""
    # Bundles are kept in SCRATCH/tools, keyed by the linker binary's path,
    # size and mtime, so repeated runs (smoke-check calls this per package)
    # do not copy and patch a large linker again.
    if args.linker in REFERENCE or args.linker == "ref":
        binaries = [args.base / binary.lstrip("/") for binary, _ in REFERENCE.values()]
    else:
        binaries = [Path(args.linker)]
    libraries = plugin_files(args.llvm_plugin) if args.llvm_plugin else {}
    stamp = [(str(b.resolve()), b.stat().st_size, b.stat().st_mtime_ns) for b in binaries]
    stamp.extend((name, str(b.resolve()), b.stat().st_size, b.stat().st_mtime_ns)
                 for name, b in sorted(libraries.items()))
    # "origin-lib": bundles made before bin/.corpus-tool-lib existed.
    key = hashlib.sha256(repr((stamp, args.linker, args.argv0, str(args.base), "origin-lib")).encode()).hexdigest()[:20]
    tooltop = args.scratch / "tools" / key
    reuse = (tooltop / "ready").exists()
    if not reuse:
        tooltop = Path(tempfile.mkdtemp(dir=args.scratch, prefix="tool-"))
    tools: dict[str, tuple[Path, list[str]]] = {}
    if args.linker == "ref":
        names = ["ref-lld", "ref-bfd"]
    elif args.linker in REFERENCE:
        names = [args.linker]
    else:
        names = []
    for name in names:
        binary, argv0 = REFERENCE[name]
        d = tooltop / name
        argv0 = args.argv0 or argv0
        if not reuse:
            bundle_tool(Path(binary), args.base, d, argv0)
        tools[name.removeprefix("ref-")] = (d, [f"/corpus-tool/bin/{argv0}"])
    if not names:
        # A linker under test runs under the name matching each record's
        # reference flavor (ld.lld or ld.bfd) unless --argv0 forces one:
        # one bundle, the second name a hard link to the same patched copy.
        first = None
        for flavor, name in (("lld", "ld.lld"), ("bfd", "ld.bfd")):
            name = args.argv0 or name
            if not reuse:
                if first is None:
                    bundle_tool(Path(args.linker), None, tooltop / "test", name)
                    bundle_plugin(libraries, tooltop / "test/lib")
                    first = name
                elif name != first:
                    os.link(tooltop / "test/bin" / first, tooltop / "test/bin" / name)
            tools[flavor] = (tooltop / "test", [f"/corpus-tool/bin/{name}"])
    if not reuse:
        (tooltop / "ready").touch()
        final = args.scratch / "tools" / key
        final.parent.mkdir(exist_ok=True)
        try:
            tooltop.rename(final)
        except OSError:  # another run finished the same bundle first
            shutil.rmtree(tooltop)
        tools = {f: (final / d.name, prefix) for f, (d, prefix) in tools.items()}
    return tools


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--store", type=Path, default=Path("/root/gentoo-corpus/store"))
    ap.add_argument("--base", type=Path, default=Path("/root/gentoo-corpus/base"))
    ap.add_argument("--linker", default="ref-lld")
    ap.add_argument("--llvm-plugin", type=Path,
                    help="bundle a trusted host LLVMgold.so for Bald links with LLVM bitcode")
    ap.add_argument("--argv0", default=None)
    ap.add_argument("--scratch", type=Path, default=Path("/root/gentoo-corpus/scratch"))
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--compare-bytes", action="store_true",
                    help="require byte-identical output (reference replays)")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--keep-outputs", type=Path,
                    help="copy each successful output to DIR/<record>.out")
    ap.add_argument("--root-links-file", type=Path,
                    help="JSON list of build-root symlinks (default: read from --base); "
                         "records carrying root_symlinks use their own")
    ap.add_argument("records", nargs="+", type=Path)
    args = ap.parse_args()
    if args.llvm_plugin and (args.linker == "ref" or args.linker in REFERENCE):
        ap.error("--llvm-plugin requires a test linker")
    args.scratch.mkdir(parents=True, exist_ok=True)
    if args.keep_outputs:
        args.keep_outputs.mkdir(parents=True, exist_ok=True)
    if args.root_links_file:
        args.root_links = json.loads(args.root_links_file.read_text())
    else:
        args.root_links = base_root_links(args.base)

    tools = prepare_tools(args)

    def run(p: Path) -> dict:
        flavor = json.loads(p.read_text()).get("flavor", "lld")
        tool = tools.get(flavor) or next(iter(tools.values()))
        return replay_one(args, *tool, p)

    records = []
    for r in args.records:
        records.extend(sorted(r.glob("*.json")) if r.is_dir() else [r])
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(run, records))
    counts: dict[str, int] = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print(json.dumps(counts, sort_keys=True))
    if args.json:
        args.json.write_text(json.dumps(results, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
