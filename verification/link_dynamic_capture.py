"""Capture actual incremental dynamic commands, including the pre-store plans."""
from collections import Counter
from contextlib import chdir
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess

from link_dynamic import execute
from link_history import assemble, install
from link_dynamic_sites import DRIVER
from link_observe import instrument
from link_observed import captures
from link_observed_build import build
from link_reference_tools import require, run
import link_stores


def probe(root):
    crates = {"bald-link-outcome", "bald-native-runtime", "bald-elf-relink",
              "bald-elf-driver", "bald-output-patch", *link_stores.SITES}
    return build(root, lambda c, s: instrument(c, s, driver=DRIVER), crates)


def soname(key):
    return f"lib{key}.so"


@dataclass(frozen=True)
class Options:
    now: bool = False
    relro: bool = False
    pack: bool = False
    style: str = "gnu"
    new_dtags: bool = True
    path: str = ""
    symbolic: str = ""
    script: str = ""

    def argv(self, dst):
        flags = ["-z", "now" if self.now else "lazy", "-z", "relro" if self.relro else "norelro",
                 "--hash-style=" + self.style,
                 "--enable-new-dtags" if self.new_dtags else "--disable-new-dtags"]
        if self.pack:
            flags.extend(["-z", "pack-relative-relocs"])
        if self.path:
            flags.extend(["-rpath", self.path])
        if self.symbolic:
            flags.append(self.symbolic)
        if dst == 0:
            flags.extend(["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"])
        else:
            flags.extend(["-shared", "-soname", soname(dst)])
        if self.script:
            flags.extend(["--version-script", "version.map"])
        return flags


def invoke(work, flags, inputs, warm, reject):
    env = dict(os.environ, BALD_CACHE=str(work / "cache") if warm else "0",
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    output = "warm" if warm else "cold"
    mode = "--incremental" if warm else "--no-incremental"
    args = ["./ld.lld", "--no-fork", "--threads=1", "--stats", mode, "--build-id=none",
            "--eh-frame-hdr", *flags, "-o", output, *inputs]
    result = subprocess.run(args, env=env, cwd=work, text=True, capture_output=True, timeout=30)
    if reject:
        require(result.returncode > 0 and reject in result.stderr, (args, result))
        return "rejected", result.stderr
    require(not result.returncode, (args, result.stderr))
    fast = re.search(r"bald: (patch|replace|null)-link:", result.stderr)
    if fast:
        require(warm, "unexpected cold reuse")
        return fast[1], result.stderr
    require(re.search(r"bald:\s+write:", result.stderr), (args, result.stderr))
    return "full", result.stderr


def capture(work, snap, log, route):
    lines = log.splitlines()
    events = [s.removeprefix("BALD_OBS ") for s in lines if s.startswith("BALD_OBS ")]
    require(events and events[0].startswith("argv "), log)
    (snap / "observed").write_text("\n".join(events) + "\n")
    for stem, path, selected in [("BALD_PATCH ", "obs-patch-plan", "patch"),
                                 ("BALD_QUEUE ", "obs-stores-queue", "replace")]:
        count = sum(s.startswith(stem) for s in lines)
        require(count == int((work / path).exists()) == int(route == selected), (route, log))
    for path in captures(work):
        path.rename(snap / path.name)


class Project:
    """Give each output path its own caches and each producer its own provider tree."""

    def __init__(self, root, bald, observer, ref):
        self.root = root
        self.bald = bald
        self.observer = observer
        self.ref = ref
        self.reference = root / "reference"
        self.reference.mkdir()
        self.records = []
        self.routes = Counter()
        self.actions = {}
        self.commands = {}
        self.destinations = {}

    def directory(self, key, tree):
        w = self.root / tree / str(key)
        if not w.exists():
            w.mkdir(parents=True)
            (w / "ld.lld").symlink_to(self.observer if tree == "observed" else self.bald)
        return w

    def step(self, dst, role, src, *, libs=(), runtime=(), options=Options(), expect=None,
             reject=None, routes=(), more=(), load=None, loader=None):
        def validate(image):
            if expect is not None:
                execute(image, expect)
            if load:
                load(Path(image).resolve())

        snap = self.root / str(len(self.records))
        snap.mkdir()
        files = snap / "inputs"
        files.mkdir()
        flags = options.argv(dst)
        args = ["main.o"]
        assemble(files, "main", src)
        for i, unit in enumerate(more):
            assemble(files, f"more{i}", unit)
            args.append(f"more{i}.o")
        (files / "temp.o").unlink()
        if options.script:
            (files / "version.map").write_text(options.script)
        for unit in files.iterdir():
            install(self.reference / unit.name, unit.read_bytes())
        direct = [soname(x) if isinstance(x, int) else x for x in libs]
        args.extend(direct)
        deps = {x for x in (*libs, *runtime) if isinstance(x, int)}
        reference = self.reference / "new"
        command = [self.ref, "--flavor", "ld.lld", "-o", "new", *flags, *args]
        if runtime:
            command.extend(["--runtime", *map(soname, runtime)])
        self.commands[snap] = command
        with chdir(self.reference):
            if reject:
                run(*command, failure="uncaught exception")
                require(not reference.exists(), "Lean published a failed link")
            else:
                run(*command)
                validate("new")
                (snap / "fresh").write_bytes(reference.read_bytes())
                reference.replace(self.reference / (soname(dst) if dst else "app"))
        if loader is not None:
            # The Lean TLS linker supplies the glibc resolver ABI implicitly.
            # Bald reads this explicit loader after all user dependencies.
            args.append("ld-linux-x86-64.so.2")
            (files / args[-1]).write_bytes(loader.read_bytes())
        for tree in ("cold", "ordinary", "observed"):
            work = self.directory(dst, tree)
            observed = tree == "observed"
            output = "cold" if tree == "cold" else "warm"
            for unit in files.iterdir():
                install(work / unit.name, unit.read_bytes())
            for key in deps:
                library = (self.directory(key, tree) / output).read_bytes()
                install(work / soname(key), library)
                if observed:
                    (files / soname(key)).write_bytes(library)
            for path in captures(work):
                path.unlink()
            if tree == "cold":
                invoke(work, flags, args, False, reject)
                if not reject:
                    with chdir(work):
                        validate(output)
                continue
            before = (work / "warm").read_bytes() if reject else None
            route, log = invoke(work, flags, args, True, reject)
            warm = (work / "warm").read_bytes()
            require(not routes or route in routes, (dst, len(self.records), route, routes, log))
            if reject:
                require(before == warm, "a rejected edit modified the last good publication")
            if not reject:
                with chdir(work):
                    validate("warm")
            if not observed:
                original = route, warm
            else:
                require(original == (route, warm), "instrumentation affected route or executable bytes")
                capture(work, snap, log, route)
                (snap / "warm").write_bytes(warm)
                if reject:
                    (snap / "before").write_bytes(before)
        self.routes[route] += 1
        if role == "consumer" and expect is not None:
            role = f"exit-{expect}"
        if role == "nested":
            require(expect is not None, "missing nested status")
            role = f"nested-{expect}"
        self.records.append(" ".join(map(str, (role, route, snap, *runtime))))
        if not reject:
            self.destinations[snap] = dst
            self.actions[snap] = validate
        return snap
