"""Use the same stock rattle_join action on a full Cargo executable."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import link_build as link
from verified import TARGET, WORKSPACE, tree_hash


def action(checks):
    # Use the resolved O3 closure from Bazel, including the matching Rattle
    # compiler and standard library. Validate the action before invoking it.
    package = "encoder_" + checks["package"]
    if not re.fullmatch("encoder_[0-9a-f]{64}", package) or tree_hash(WORKSPACE / package) != checks["package"]:
        raise ValueError("changed producer source")
    return link_action(package, "producer")


def link_action(package, crate):
    query = f"mnemonic(RattleLink, //{package}:shared)"
    out = subprocess.check_output(["bazel", "aquery", "--output=jsonproto", query], cwd=WORKSPACE)
    record, = json.loads(out)["actions"]
    args = record["arguments"]
    bindir = Path("bazel-out/k8-fastbuild/bin")
    home = bindir / package
    prefix = [str(bindir / "rattle"), "link", "--crate-name", "shared", "--threads", "1",
              "--output", str(home / "shared.unproved"), "--unproved", "--image", str(home / "libshared_image.so")]
    if (record["mnemonic"] != "RattleLink" or args[:len(prefix)] != prefix
            or args[-1] != str(home / f"{crate}.crates.rts")
            or any(not Path(a).is_relative_to(bindir) or ".." in Path(a).parts
                   or not a.endswith((".rts", ".rto")) for a in args[len(prefix):])):
        raise ValueError("review the new Rattle link action")
    return args, WORKSPACE / home


def closure(args, home):
    inputs = [args[0], args[10], *args[11:], home / "libexports.lo"]
    return {str((WORKSPACE / path).relative_to(WORKSPACE)): link.file_hash(WORKSPACE / path)
            for path in inputs}


def apply(args, image, dest):
    command = args.copy()
    command[7] = str(dest)
    command[10] = str(image)
    subprocess.run(command, cwd=WORKSPACE, check=True)


def check_sections(path, library):
    elf = link.dynamic(path)
    sections = subprocess.check_output(["readelf", "-SW", path], text=True)
    if (library in elf or "(RPATH)" in elf or "(RUNPATH)" in elf
            or ".rattle.imports" not in sections or ".rattle.text" not in sections
            or ".note.gnu.build-id" in sections):
        raise ValueError("unexpected dependency, missing code or stale build identifier")
    headers = subprocess.check_output(["readelf", "-lW", path], text=True)
    if "GNU_RELRO" not in headers or "GNU_STACK" not in headers or "RWE" in headers:
        raise ValueError("changed executable protections")


def identity(path):
    check_sections(path, link.LIB)
    # A successful --version also exercises the loader and constructors.
    env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD")}
    version = subprocess.check_output([path, "--version"], env=env, text=True).strip()
    return dict(program=link.file_hash(path), version=version, bytes=path.stat().st_size)


def build(root, source, directory, checks):
    args, home = action(checks)
    before = closure(args, home)
    dest = root / "joined"
    dest.mkdir()
    # The input ELF is a set of stubs, never execute it. First verify the
    # queried action exactly reproduces the already-tested shared image.
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        scratch = Path(tmp)
        apply(args, home / "libshared_image.so", scratch / "reference")
        if link.file_hash(scratch / "reference") != checks["binary"]:
            raise ValueError("could not reproduce the tested producer")
        shutil.copyfile(home / "libexports.lo", scratch / "libbald_relr.a")
        # This producer uses no Rust shims, only direct C imports resolved
        # from the executable and libc. A new import must fail the link.
        # A pre-join build ID would identify the initial stubs. Suppress it
        # and identify the final file by its digest, preserving ThinLTO.
        command = ["cargo", "rustc", "--release", "-j2", "--locked", "--offline",
                   "--target", TARGET, "-p", "bald", "--bin", "bald", "--message-format=json-render-diagnostics",
                   "--", "-L", f"native={scratch}", "-Clink-arg=-Wl,--strip-debug,--build-id=none"]
        env = dict(os.environ, CARGO_TARGET_DIR=str(directory), CARGO_INCREMENTAL="0")
        with (root / "joined.jsonl").open("x") as log:
            subprocess.run(command, cwd=source, env=env, stdout=log, check=True)
        image = directory / TARGET / "release/bald"
        if link.LIB in link.dynamic(image):
            raise ValueError("unexpected dynamic producer")
        original = link.file_hash(image)
        apply(args, image, dest / "bald")
        if closure(args, home) != before or link.file_hash(image) != original:
            raise ValueError("changed link inputs")
    info = dict(closure=before, initial=original, assurance="unproved", reference=checks["binary"],
                **identity(dest / "bald"))
    (root / "joined.json").write_text(json.dumps(info, sort_keys=True, indent=2) + "\n")
    print("Joined", info["version"], info["program"], info["bytes"], flush=True)


def verify(root, selected):
    data = json.loads((root / "joined.json").read_text())
    actual = identity(root / "joined/bald")
    if (any(data[k] != v for k, v in actual.items()) or data["version"] != selected["version"]
            or data["reference"] != selected["checks"]["binary"] or data["assurance"] != "unproved"):
        raise ValueError("joined image changed")
    return data
