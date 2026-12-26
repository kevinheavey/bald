"""Opt-in native ELF runs from a stable copy of a clean Bald checkout on Linux.

    scripts/test-focused.py --reuse-dir /scratch/aeneas --host-id "$IMAGE_DIGEST" elf_options_output

Use a new private directory per topic on a trusted local filesystem. Keep
inputs fixed during the run. Only use a host ID covering immutable inputs
outside the checkout (toolchains, SDKs, system libraries, Cargo home and
external dependencies). Pass each additional mutable file by absolute path
with --external-input. If uncertain omit --host-id for an isolated cold run.
Use absolute external paths and no ancestor Cargo config. Tests must work
without Git metadata. Root target/ is reserved for generated output.
Old builds can be removed by retiring the directory between runs.
"""

import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile


def fingerprint(root, extras=()):
    digest = hashlib.sha256()

    def visit(path, name):
        mode = path.lstat().st_mode
        digest.update(json.dumps([name, mode if name else 0]).encode())
        if stat.S_ISDIR(mode):
            for child in sorted(path.iterdir()):
                if path != root or child.name not in (".git", "target"):
                    visit(child, f"{name}/{child.name}")
        elif stat.S_ISREG(mode):
            digest.update(hashlib.sha256(path.read_bytes()).digest())
        elif (stat.S_ISLNK(mode) and not path.readlink().is_absolute()
              and path.resolve(strict=True).is_relative_to(root)):
            digest.update(json.dumps(os.readlink(path)).encode())
        else:
            raise ValueError(f"unsupported input: {path}")

    visit(root, "")
    for path in extras:
        if not path.is_absolute() or not path.is_file():
            raise ValueError(f"expected absolute external file: {path}")
        resolved = path.resolve(strict=True)
        if resolved != path:
            digest.update(json.dumps(["resolved", str(resolved)]).encode())
        visit(resolved, str(path))
    return digest.hexdigest()


def identity(root, options, env):
    tools = [subprocess.check_output([tool, "-vV"], cwd=root, env=env).decode()
             for tool in ("cargo", env.get("RUSTC", "rustc"))]
    inputs = [options.host_id, fingerprint(root, options.external_input), tools, env]
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def run(root, options, command):
    cache = options.reuse_dir.resolve()
    if cache.is_relative_to(root) or any((d / ".git").exists() for d in (cache, *cache.parents)):
        raise ValueError("keep --reuse-dir outside Git")
    for parent in (*root.parents, cache, *cache.parents):
        if any((parent / ".cargo" / name).exists() for name in ("config", "config.toml")):
            raise ValueError(f"ancestor Cargo configuration in {parent}")
    cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    if cache.stat().st_uid != os.getuid() or cache.stat().st_mode & 0o077:
        raise ValueError("expected a private topic directory (mode 700)")
    with (cache / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return locked_run(root, options, command, cache)


def locked_run(root, options, command, cache):
    # Normalize checkout-dependent environment entries in both the key and
    # the actual child. Never inherit a shared build or target directory.
    env = dict(os.environ)
    for key in ("PWD", "OLDPWD", "_", "CARGO_TARGET_DIR", "CARGO_BUILD_BUILD_DIR", "CARGO_BUILD_TARGET_DIR"):
        env.pop(key, None)
    key = identity(root, options, env)
    stamp = cache / "last-success"
    previous = stamp.read_text().splitlines() if stamp.is_file() else []
    stamp.unlink(missing_ok=True)
    source = None
    reusable = bool(options.host_id and options.host_id.strip())
    if reusable and len(previous) == 2 and previous[0] == key:
        candidate = Path(previous[1])
        if (candidate.parent == cache and candidate.name.startswith("run-")
                and not candidate.is_symlink() and candidate.is_dir()
                and not (candidate / "target").is_symlink()
                and identity(candidate, options, env) == key):
            source = candidate
    if source is None:
        source = Path(tempfile.mkdtemp(prefix="run-", dir=cache))
        shutil.copytree(root, source, dirs_exist_ok=True, symlinks=True,
                        ignore=lambda d, names: (".git", "target") if Path(d) == root else ())
        if identity(source, options, env) != key:
            raise ValueError("checkout or toolchain differs at stable build path")

    target = str(source / "target")
    child = dict(env, PWD=str(source), CARGO_TARGET_DIR=target, CARGO_BUILD_BUILD_DIR=target)
    result = subprocess.run(command, cwd=source, env=child)
    if result.returncode:
        return result.returncode
    if reusable:
        if identity(source, options, env) != key or identity(root, options, env) != key:
            raise ValueError("inputs changed during focused tests")
        stamp.write_text(f"{key}\n{source}\n")
    return 0
