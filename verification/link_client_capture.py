"""Capture library replacements and relink only the explicitly edited path."""
from collections import Counter
from contextlib import chdir
from dataclasses import dataclass
from pathlib import Path
import shutil
import subprocess

from link_dynamic_capture import Options, capture, invoke, soname
from link_history import install
from link_libc import INTERP
from link_observed import captures
from link_reference_tools import assemble, require, run

LOADER = Path(INTERP).name
LIBC = "libc.so.6"
START = ["Scrt1.o", "crti.o", "crtbeginS.o"]
END = ["crtendS.o", "crtn.o"]
TREES = ("cold", "ordinary", "observed")


def execute(path, status, output):
    for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        p = subprocess.run([path.resolve()], env=env, capture_output=True, timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (status, bytes(output), b""), (path, env, p))


def system(path):
    return Path(INTERP) if path == LOADER else Path(run("gcc", "-print-file-name=" + path).strip())


def frame(files):
    # Supply only the prologues and epilogues that Lean emits around
    # the two call fragments. The PIEs use the real system CRT files.
    head = tail = ""
    for name in ("init", "fini"):
        section = f'.section .{name},"ax",@progbits\n'
        head += section + f'.globl _{name}\n.hidden _{name}\n_{name}:\nendbr64\nsub $8,%rsp\n'
        tail += section + 'add $8,%rsp\nret\n'
    with chdir(files):
        assemble("crti", head)
        assemble("crtn", tail)


@dataclass(frozen=True)
class Image:
    dst: int
    mode: str
    objects: tuple
    direct: tuple = ()
    runtime: tuple = ()
    loader: bool = False
    options: Options = Options(relro=True, style="both", path="$ORIGIN")

    @property
    def pie(self):
        return self.mode in {"startup", "raw"}

    @property
    def out(self):
        return f"app{self.dst}" if self.pie else soname(self.dst)

    def inputs(self, files):
        args = []
        for i, data in enumerate(self.objects):
            args.append(f"more{i-1}.o" if i else "main.o")
            (files / args[-1]).write_bytes(data)
        user = [*args, *map(soname, self.direct)]
        if self.mode == "startup":
            native = [*START, *args, *END, *map(soname, self.direct), LIBC, LOADER]
        elif self.mode == "language":
            frame(files)
            native = ["crti.o", *args, "crtn.o", *map(soname, self.direct)]
        else:
            native = list(user)
        if self.loader:
            native.append(LOADER)
        for name in native:
            if name not in user and not (files / name).exists():
                (files / name).symlink_to(system(name).resolve(strict=True))
        return user, native


class Clients:
    def __init__(self, project):
        self.p = project
        self.root = project.root
        self.records = []
        self.routes = Counter()
        self.actions = Counter()
        self.live = {}
        self.checks = 0
        self.history = []
        for tree in TREES:
            (self.root / tree).mkdir()

    def native(self, tree, snap, job, flags, args, action):
        isolated = action == "withhold"
        key = f"isolated-{snap.name}" if isolated else job.dst
        work = self.p.directory(key, tree)
        warm = tree != "cold"
        observed = tree == "observed"
        exe = work / ("warm" if warm else "cold")
        for path in captures(work):
            path.unlink()
        for name in args:
            path = snap / "inputs" / name
            if name in map(soname, job.direct):
                data = (self.root / tree / name).read_bytes()
                if observed:
                    path.write_bytes(data)
            else:
                data = path.read_bytes()
            install(work / name, data)
        if observed:
            for key in job.runtime:
                name = soname(key)
                shutil.copyfile(self.root / tree / name, snap / "inputs" / name)
        refusal = action == "refuse"
        before = exe.read_bytes() if refusal else None
        route, log = invoke(work, flags, args, warm, "duplicate symbol" if refusal else None)
        file = exe.read_bytes()
        if refusal:
            require(file == before, "native refusal changed the file")
        if observed:
            capture(work, snap, log, route)
            (snap / "warm").write_bytes(file)
            if refusal:
                (snap / "before").write_bytes(before)
        if action == "accept":
            shutil.copy2(exe, self.root / tree / job.out)
        return route, file

    def step(self, job, expected, *, action="accept", routes=()):
        snap = self.root / str(len(self.records))
        inputs = snap / "inputs"
        inputs.mkdir(parents=True)
        user, native = job.inputs(inputs)
        flags = job.options.argv(0 if job.pie else job.dst)
        reference = self.p.reference
        for name in user[:len(job.objects)]:
            shutil.copyfile(inputs / name, reference / name)
        with chdir(reference):
            args = [*flags, *(["--glibc"] if job.mode == "startup" else []), *user]
            if job.runtime:
                args += ["--runtime", *map(soname, job.runtime)]
            run(self.p.ref, "-o", "candidate", *args,
                failure="uncaught exception" if action == "refuse" else None)
            if action == "refuse":
                require(not Path("candidate").exists(), "published a refused reference link")
            else:
                shutil.copy2("candidate", snap / "fresh")
                if action == "accept":
                    Path("candidate").replace(job.out)
                else:
                    Path("candidate").unlink()
        _, ordinary, observed = [self.native(tree, snap, job, flags, native, action) for tree in TREES]
        require(ordinary == observed, ("different instrumented result", snap))
        route, file = observed
        require(not routes or route in routes, (snap, route, routes))
        if action != "refuse":
            require(file != (snap / "fresh").read_bytes(), "expected independent layouts")
        if action == "accept":
            self.live.pop(job.dst, None)
            self.checks += sum(job.dst in (*x.direct, *x.runtime) for x in self.live.values())
            self.live[job.dst] = job
        self.records.append(" ".join(map(str, (action, job.dst, job.mode, route, snap, *job.runtime))))
        self.history.append((snap, job if action == "accept" else None, expected))
        self.routes[route] += 1
        self.actions[action] += 1
        for folder in [reference, *(self.root / tree for tree in TREES)]:
            self.verify(folder, expected)
        return snap

    @staticmethod
    def verify(folder, expected):
        for dst, (code, data) in expected.items():
            execute(folder / f"app{dst}", code, data)

    def replay(self, tool, *args):
        log = run(tool, *args, source="\n".join(self.records)+"\n", timeout=360)
        fast = sum(self.routes[k] for k in ["null", "patch", "replace"])
        msg = (f"Compared {self.actions['accept']} publications ({fast} fast), "
               f"{self.checks} incumbent checks, {self.actions['refuse']} refused, "
               f"{self.actions['withhold']} withheld.")
        require(msg in log, (log, msg))
        repaired = self.root / "repaired"
        repaired.mkdir()
        for snap, job, expected in self.history:
            if job is not None:
                out = repaired / job.out
                shutil.copyfile(snap / "repaired", out)
                if job.pie:
                    out.chmod(0o700)
            self.verify(repaired, expected)
        print(msg, dict(self.routes))
        return log
