"""Compile a crate once in the sandbox and keep its links, and how Cargo would run its tests."""

import contextlib
import json
import os
from pathlib import Path
import re
import time

from store import (ROOT, add_blobs, archive, base, crates, fresh, lock, lock_of, read_json, sandbox, sha256, unpack_crate, vendor, write_json)

GNU, MUSL = "x86_64-unknown-linux-gnu", "x86_64-unknown-linux-musl"
# What each mode adds to a build. Modes with the same `share` use one directory for compiled dependencies.
MODES = {
    "debug": dict(share="debug"),
    "release": dict(share="release", args=["--release"]),
    # Three edits of a source file, each compiled incrementally over the last. See `edits`.
    "edit": dict(share="debug", env={"CARGO_INCREMENTAL": "1"}, edits=True),
    "lto": dict(share="lto", args=["--release"], env={"CARGO_PROFILE_RELEASE_LTO": "fat", "CARGO_PROFILE_RELEASE_CODEGEN_UNITS": "1"}),
    "abort": dict(share="abort", args=["--release"], env={"CARGO_PROFILE_RELEASE_PANIC": "abort", "CARGO_PROFILE_RELEASE_DEBUG": "line-tables-only"}),
    "split": dict(share="split", env={"CARGO_PROFILE_DEV_SPLIT_DEBUGINFO": "unpacked"}),
    "musl": dict(share="musl", target=MUSL),
    "static": dict(share="static", target=GNU, flags="-C target-feature=+crt-static"),
    "nopie": dict(share="nopie", target=GNU, flags="-C relocation-model=static"),
    "dylib": dict(share="dylib", flags="-C prefer-dynamic"),
    # GNU ld in place of the LLD that rustc brings.
    "bfd": dict(share="bfd", flags="-C linker-features=-lld -C link-self-contained=-linker"),
}
ENV = {"PATH": "/rust/bin:/usr/bin:/bin", "HOME": "/w/home", "CARGO_HOME": "/w/cargo", "CARGO_TARGET_DIR": "/w/target", "CARGO_INCREMENTAL": "0",
       "CARGO_NET_OFFLINE": "true", "LIBCLANG_PATH": "/usr/lib/llvm-18/lib", "LANG": "C.UTF-8", "TERM": "dumb", "USER": "corpus",
       "CC_x86_64_unknown_linux_musl": "musl-gcc"}
TARGET_LIMIT = int(os.environ.get("RUST_CORPUS_TARGET_GB", "20")) << 30


def unit_path(name, mode):
    return ROOT/"units"/name/f"{mode}.json.gz"


def size_of(folder):
    """The disk space of a directory, in which another process may delete files."""
    total = 0
    for at, _, files in os.walk(folder):
        for file in files:
            with contextlib.suppress(FileNotFoundError):
                total += os.lstat(os.path.join(at, file)).st_blocks*512
    return total


def edits(source):
    """Yield edits, each a list of candidates of which the first that compiles is used: (file, new text).

    The first puts a branch that is never taken in a function, the second also adds a function and data that this
    branch uses, and the third moves every line of the file.
    """
    files = sorted((path for path in source.rglob("*.rs") if path.stat().st_size < 1 << 20 and path.name != "build.rs"
                    and path.relative_to(source).parts[0] not in ("tests", "benches", "examples")), key=lambda path: -path.stat().st_size)[:8]
    first, second = [], []
    test = "if ::core::hint::black_box(false) {{ {} }}\n"
    for path in files:
        text = path.read_text(errors="replace")
        body = text.split("#[cfg(test)]")[0]
        found = list(re.finditer(r"^ *(pub(\([a-z]+\))? )?fn \w+[^;{}]*\{\n", body, re.M))
        for match in found[len(found)//2:][:3]:
            for made, code, more in ((first, '::core::panic!("bald edit {}", ::core::line!());', ""), (
                    second, "bald_edit(::core::hint::black_box(7));",
                    "\n#[inline(never)]\nfn bald_edit(n: usize) {\n    static WORDS: [&str; 3] = [\"one\", \"two\", \"three\"];\n"
                    "    ::core::panic!(\"bald edit {} {:?}\", WORDS[n % 3], WORDS);\n}\n")):
                made.append((path, text[:match.end()]+test.format(code)+text[match.end():]+more))
    yield first
    yield second
    texts = [(path, path.read_text(errors="replace")) for path in files]
    yield [(path, text[:at.start()]+"\n\n\n"+text[at.start():]) for path, text in texts if (at := re.search(r"^(pub |fn |struct |enum |impl|static |const )", text, re.M))]


def trim_targets(share):
    """Delete compiled dependencies while all of them take more than the limit, those not used for longest first."""
    times = {}
    for path in (ROOT/"work"/"target").iterdir():
        with contextlib.suppress(FileNotFoundError):
            times[path] = path.stat().st_mtime
    folders = sorted(times, key=lambda path: (path.name == share, times[path]))
    sizes = {path: size_of(path) for path in folders}
    for path in folders:
        if sum(sizes.values()) <= TARGET_LIMIT:
            return
        if path.name == share:
            fresh(path)
        else:
            with lock(f"target-{path.name}", wait=False) as ours:
                if ours:
                    fresh(path).rmdir()
                    sizes[path] = 0


def compile_(name, mode):
    """Build a crate in one mode, while no other process uses the same compiled dependencies."""
    share = MODES[mode]["share"]
    with lock(f"target-{share}"):
        (ROOT/"work"/"target"/share).mkdir(parents=True, exist_ok=True)
        trim_targets(share)
        os.utime(ROOT/"work"/"target"/share)
        compile_locked(name, mode)


def compile_locked(name, mode):
    """Build a crate in one mode. The unit says how it went, also where only some of its targets compile."""
    started, pin, how, place = time.time(), crates()[name], MODES[mode], base()
    work = fresh(ROOT/"work"/f"build.{os.getpid()}")
    target = ROOT/"work"/"target"/how["share"]
    # The crate's own programs have to be linked again to be recorded.
    for path in target.glob(f"**/build/{name}"):
        fresh(path)
    for path in (target, work/"w/src", work/"w/home", work/"w/cargo", work/"w/target", work/"cap"):
        path.mkdir(parents=True, exist_ok=True)
    source = work/"w/src"/f"{name}-{pin['version']}"
    unpack_crate(pin["sha256"], name, pin["version"], source)
    (source/"Cargo.lock").write_text(lock_of(name))
    (work/"w/cargo/config.toml").write_text('[source.crates-io]\nreplace-with = "vendor"\n[source.vendor]\ndirectory = "/vendor"\n')
    vendor(name, work/"vendor")
    (ROOT/"cas").mkdir(exist_ok=True)
    here = Path(__file__).resolve().parent
    binds = [(work/"w", "/w", True), (target, "/w/target", True), (work/"cap", "/cap", True), (work/"vendor", "/vendor", False), (ROOT/"src", "/src", False),
             (ROOT/"cas", "/cas", False), (here/"guest", "/shim", False)]
    triple = how.get("target", GNU).upper().replace("-", "_")
    env = {**ENV, **how.get("env", {}), **pin.get("env", {}), "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER": "/shim/cc",
           f"CARGO_TARGET_{triple}_LINKER": "/shim/cc", f"CARGO_TARGET_{triple}_RUNNER": "/shim/runner"}
    if "flags" in how:
        env[f"CARGO_TARGET_{triple}_RUSTFLAGS"] = how["flags"]
    args = ["--locked", "--offline", *how.get("args", []), *(["--target", how["target"]] if "target" in how else []), *pin.get("args", [])]
    log = []

    def cargo(*command, runner=False):
        code, text = sandbox(place, binds, ["/rust/bin/cargo", *command[:1], *args, *command[1:]], env, f"/w/src/{source.name}", pin.get("timeout", 2400))
        log.append(f"$ cargo {' '.join(command)}\n{text}")
        return code, text

    def links():
        return sorted((work/"cap/links").glob("*.json"))
    states, built = [], []
    code, text = cargo("build", "--tests", "--keep-going", "--message-format=json-render-diagnostics")
    for line in text.splitlines():
        if line.startswith('{"reason":"compiler-artifact"'):
            artifact = json.loads(line)
            if artifact["manifest_path"] == f"/w/src/{source.name}/Cargo.toml" and artifact["executable"] and artifact["profile"]["test"]:
                built.append((artifact["target"]["kind"][0], artifact["target"]["name"]))
    plain, _ = cargo("build", "--keep-going")
    if code == 0:
        cargo("test", "--tests", "--no-fail-fast")
    else:
        # One test target that does not compile would stop them all.
        for kind, target_name in built:
            flag = {"test": ["--test", target_name], "bin": ["--bin", target_name]}.get(kind, ["--lib"])
            cargo("test", *flag)
    states.append(len(links()))
    if how.get("edits") and plain == 0:
        for candidates in list(edits(source)):
            for path, text in candidates:
                old = path.read_text(errors="replace")
                path.write_text(text)
                # Test programs that did not compile before may still not.
                if cargo("build", "--tests", "--keep-going")[0] == code and cargo("build")[0] == 0 and len(links()) >= states[-1]+max(1, len(built)):
                    states.append(len(links()))
                    break
                path.write_text(old)
                # What it did link does not belong to the next candidate.
                for link in links()[states[-1]:]:
                    link.unlink()
    save(name, mode, work, target, source, states, dict(
        complete=code == 0 and plain == 0, seconds=round(time.time()-started, 1), log="\n".join(log)[-60_000:]))
    fresh(work).rmdir()


def save(name, mode, work, target, source, states, facts):
    records = []
    for path in sorted((work/"cap/links").glob("*.json")):
        records.append(json.loads(path.read_text()))
    add_blobs(work/"cap/blobs")
    tests = [json.loads(path.read_text()) for path in sorted((work/"cap/tests").glob("*.json"))]
    for test in tests:
        for variable in ("CARGO_NET_OFFLINE", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER"):
            test["env"].pop(variable, None)

    def real(path):
        """Where the host has a file of the sandbox."""
        return target/os.path.relpath(path, "/w/target")
    # Cargo gives a program a second name, as a hard link in the profile's directory.
    outs = {}
    for record in records:
        if record["out"].startswith("/w/target/") and real(record["out"]).is_file():
            outs[real(record["out"]).stat().st_ino] = record["out"]
    second = {}
    for folder in {real(re.split("/(?:build|deps)/", out)[0]) for out in outs.values()}:
        for path in folder.iterdir():
            if path.is_file() and path.stat().st_ino in outs:
                second["/w/target/"+str(path.relative_to(target))] = outs[path.stat().st_ino]
    # What a build script wrote can be needed to run the tests.
    extra, blobs = {}, fresh(work/"extra")
    for folder in {test["env"]["OUT_DIR"] for test in tests if "OUT_DIR" in test["env"]}:
        for path in real(folder).rglob("*") if folder.startswith("/w/target/") else ():
            if path.is_file() and not path.is_symlink() and path.suffix not in (".a", ".o", ".d") and path.stat().st_size < 8 << 20:
                sha = sha256(path)
                if not (blobs/sha).exists():
                    (blobs/sha).write_bytes(path.read_bytes())
                extra["/w/target/"+str(path.relative_to(target))] = [sha, path.stat().st_mode & 0o777]
    add_blobs(blobs)
    write_json(unit_path(name, mode), dict(facts, name=name, mode=mode, base=base().name, source=source.name, states=states, links=records, tests=tests,
                                           second=second, extra=extra))
    # Programs are the bulk of a build, and no later crate needs them.
    for out in {record["out"] for record in records}:
        if out.startswith("/w/target/") and ".so" not in Path(out).name and not Path(out).name.startswith("build_script"):
            real(out).unlink(missing_ok=True)
    for path in second:
        real(path).unlink(missing_ok=True)


def is_built(name, mode):
    """Whether a unit is recorded, for the version that is pinned now."""
    path = unit_path(name, mode)
    return path.exists() and read_json(path)["source"] == f"{name}-{crates()[name]['version']}"


def missing_sources(name):
    return not archive(crates()[name]["sha256"]).exists()
