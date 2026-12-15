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
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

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
    # argv and /proc/self/cmdline match a normal invocation.
    subprocess.run(["patchelf", "--set-interpreter", f"/corpus-tool/lib/{loader}",
                    str(dest / "bin" / argv0)], check=True)
    return [prog]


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
        with open(fp, "wb") as out:
            r = subprocess.run(["zstd", "-q", "-d", "-c", str(blob)], stdout=out)
        if r.returncode != 0:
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
        if lp.is_symlink() and not lp.exists() and not dest.exists():
            dest.mkdir(parents=True, exist_ok=True)
    # Files the linker writes besides the output, and directories a path
    # argument walks through before "..", must exist (CMake passes
    # --dependency-file=DIR/link.d; version scripts arrive as a/b/../../x.map).
    args = list(record.get("args", []))
    # Paths inside response files need the same directories.
    for rsp in record.get("response_files", []):
        rp = root / rsp.get("real", rsp["path"] if rsp["path"].startswith("/")
                            else os.path.join(cwd, rsp["path"])).lstrip("/")
        try:
            args += shlex.split(rp.read_text(errors="surrogateescape"))
        except (OSError, ValueError):
            pass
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
            target.mkdir(parents=True, exist_ok=True)
    return problems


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


def replay_one(args, tool: Path, prefix: list[str], rec_path: Path) -> dict:
    record = json.loads(rec_path.read_text())
    result = {"record": str(rec_path), "reference_exit": record["exit"]}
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
        cmd = [
            "bwrap", "--unshare-all", "--die-with-parent", "--new-session",
            "--bind", str(root), "/", "--ro-bind", str(tool), "/corpus-tool",
            "--dev", "/dev", "--proc", "/proc", "--chdir", record["cwd"],
            "--clearenv", "--setenv", "LD_LIBRARY_PATH", "/corpus-tool/lib",
            "--setenv", "PATH", "/corpus-tool/bin", "--setenv", "LC_ALL", "C",
            *linker_env(record), *prefix, *record["args"],
        ]
        start = time.monotonic()
        try:
            proc = subprocess.run(cmd, capture_output=True, timeout=args.timeout)
        except subprocess.TimeoutExpired:
            result["status"] = "timeout"
            return result
        result["seconds"] = round(time.monotonic() - start, 4)
        result["exit"] = proc.returncode
        full_stderr = proc.stderr.decode("utf-8", "replace")
        result["stderr"] = full_stderr[:2000]
        out = record.get("output", "a.out")
        op = root / (out if out.startswith("/") else os.path.join(record["cwd"], out)).lstrip("/")
        if (proc.returncode == 0) != (record["exit"] == 0):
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
            if args.compare_bytes and not record.get("output_sha256"):
                result["status"] = "no-reference-output"
            elif args.compare_bytes:
                result["status"] = "identical" if digest == record.get("output_sha256") else "differs"
            else:
                result["status"] = "linked"
            if args.keep_outputs:
                kept = args.keep_outputs / (rec_path.stem + ".out")
                shutil.copyfile(op, kept)
                result["kept"] = str(kept)
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--store", type=Path, default=Path("/root/gentoo-corpus/store"))
    ap.add_argument("--base", type=Path, default=Path("/root/gentoo-corpus/base"))
    ap.add_argument("--linker", default="ref-lld")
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
    args.scratch.mkdir(parents=True, exist_ok=True)
    if args.keep_outputs:
        args.keep_outputs.mkdir(parents=True, exist_ok=True)
    if args.root_links_file:
        args.root_links = json.loads(args.root_links_file.read_text())
    else:
        args.root_links = base_root_links(args.base)

    # Bundles are kept in SCRATCH/tools, keyed by the linker binary's path,
    # size and mtime, so repeated runs (smoke-check calls this per package)
    # do not copy and patch a large linker again.
    if args.linker in REFERENCE or args.linker == "ref":
        binaries = [args.base / binary.lstrip("/") for binary, _ in REFERENCE.values()]
    else:
        binaries = [Path(args.linker)]
    stamp = [(str(b.resolve()), b.stat().st_size, b.stat().st_mtime_ns) for b in binaries]
    key = hashlib.sha256(repr((stamp, args.linker, args.argv0, str(args.base))).encode()).hexdigest()[:20]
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
