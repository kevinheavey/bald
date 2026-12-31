"""Time equally checked, interleaved complete processes on the same CPUs."""
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
from statistics import median
import subprocess
import time


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def cpu_ns():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e9 * (r.ru_utime + r.ru_stime))


def measure(programs, expected, *, args=(), repeats=12, workers=1, stdin=None, env=None, fds=()):
    """Rotate first position and reverse each full cycle, with one warmup."""
    prior = os.sched_getaffinity(0)
    cpus = sorted(prior)[:workers]
    if not expected or len(cpus) != workers or workers <= 0:
        raise ValueError("expected output and enough available CPUs required")
    os.sched_setaffinity(0, cpus)
    try:
        records = {name: [] for name in programs}
        names = list(programs)
        digests = {name: digest(p) for name, p in programs.items()}
        for i in range(-1, repeats):
            offset = i % len(names)
            order = names[offset:] + names[:offset]
            if i // len(names) % 2:
                order.reverse()
            for name in order:
                cpu = cpu_ns()
                start = time.monotonic_ns()
                run = subprocess.run([programs[name], *args], capture_output=True, input=stdin, env=env,
                                     pass_fds=fds, timeout=120)
                wall = time.monotonic_ns() - start
                cpu = cpu_ns() - cpu
                if run.returncode or run.stderr or run.stdout != expected:
                    raise ValueError((name, args, run))
                if i >= 0:
                    records[name].append((cpu, wall))
        if digests != {name: digest(p) for name, p in programs.items()}:
            raise ValueError("an executable changed during measurements")
        baseline = records[names[0]]
        data = {
            "args": args, "cpus": cpus, "binary_sha256": digests,
            "stdout_sha256": sha256(expected).hexdigest(), "cpu_wall_ns": records,
            "median_cpu_wall_ms": {k: [round(median(x[j] for x in v) / 1e6, 4) for j in range(2)]
                                   for k, v in records.items()},
            "paired_cpu_wall_ratio": {k: [round(median(b[j] / a[j] for a, b in zip(baseline, v, strict=True)), 4)
                                          for j in range(2)] for k, v in records.items()},
        }
        print(json.dumps(data), flush=True)
        return data
    finally:
        os.sched_setaffinity(0, prior)


def observed(argv, *, cwd, env=None, stdin=None, timeout=120):
    """One process tree on Linux, including wait4 peak RSS, with a hard timeout."""
    import signal
    import tempfile

    def expire(_signal, _frame):
        raise TimeoutError(str(argv[:2]))

    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        prior = signal.signal(signal.SIGALRM, expire)
        try:
            start = time.monotonic_ns()
            with subprocess.Popen(argv, cwd=cwd, env=env, stdin=stdin, stdout=stdout, stderr=stderr,
                                  start_new_session=True) as child:
                signal.alarm(timeout)
                try:
                    _, status, usage = os.wait4(child.pid, 0)
                    child.returncode = os.waitstatus_to_exitcode(status)
                except BaseException:
                    os.killpg(child.pid, signal.SIGKILL)
                    raise
                finally:
                    signal.alarm(0)
                wall = time.monotonic_ns() - start
        finally:
            signal.signal(signal.SIGALRM, prior)
        stdout.seek(0)
        stderr.seek(0)
        result = subprocess.CompletedProcess(argv, child.returncode, stdout.read(), stderr.read())
        stats = {"cpu_ns": round(1e9 * (usage.ru_utime + usage.ru_stime)), "wall_ns": wall,
                 "peak_kib": usage.ru_maxrss, "minor_faults": usage.ru_minflt, "major_faults": usage.ru_majflt}
        return result, stats


def monitor(folder):
    """Build a minimal parent for subprocess measurements on Linux."""
    tool = folder / "observe"
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                    Path(__file__).with_name("observe.c"), "-o", tool], check=True)
    return tool


def sample(tool, argv, *, cwd, env, timeout=120):
    """Avoid inheriting Python's peak RSS from the spawn when using wait4."""
    import signal
    import tempfile

    if not Path(argv[0]).is_absolute():
        raise ValueError("the executable must have an absolute path")
    with tempfile.TemporaryFile() as stats:
        cmd = [tool, str(stats.fileno()), *argv]
        with subprocess.Popen(cmd, start_new_session=True, pass_fds=(stats.fileno(),), cwd=cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                stdout, stderr = proc.communicate(timeout=timeout)
            except BaseException:
                os.killpg(proc.pid, signal.SIGKILL)
                raise
            if proc.returncode:
                raise RuntimeError("measurement helper failed", proc.returncode, stderr)
        stats.seek(0)
        code, *values = map(int, stats.read().split())
        keys = ["cpu_ns", "wall_ns", "peak_kib", "minor_faults", "major_faults"]
        return subprocess.CompletedProcess(argv, code, stdout, stderr), dict(zip(keys, values, strict=True))
