"""Paired release timings for static incremental ELF verification histories."""
import os
import random
from statistics import median
import subprocess
import time

from static_elf_verification import require


def timings(work, binaries, args, variants, stages, pairs, label, candidate_only=(), calibrate=False):
    """stages gives a label, an optional object rewrite and accepted warm-up modes."""
    if calibrate:
        reference = [(stage, edit, () if stage in candidate_only else modes) for stage, edit, modes in stages]
        timings(work, (binaries[0], binaries[0]), args, variants, reference, pairs, "baseline repeatability, " + label)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"))
    env.pop("BALD_INTERNAL_REPLACE_SPACING", None)
    samples = {stage: [[], []] for stage, _, _ in stages}
    for pair in range(pairs + 4):
        for which in ((0, 1) if pair % 2 == 0 else (1, 0)):
            for path in [work / "out", *work.glob("cache*")]:
                path.unlink(missing_ok=True)
            for stage, edit, modes in stages:
                if edit is not None:
                    name, data = variants[edit]
                    (work / name).write_bytes(data)
                command = [binaries[which], *(["--stats"] if pair < 4 else []), *args]
                started = time.perf_counter_ns()
                linked = subprocess.run(command, cwd=work, env=env, capture_output=True, check=True)
                elapsed = (time.perf_counter_ns() - started) / 1e6
                if pair >= 4:
                    samples[stage][which].append(elapsed)
                elif modes and (stage not in candidate_only or which == 1):
                    require(any(f"bald: {mode}:".encode() in linked.stderr for mode in modes),
                            f"{stage} expected {modes}: {linked.stderr.decode()}")
    print(f"{pairs} paired samples, {label}, milliseconds")
    print("stage      median baseline/candidate    paired delta [95% CI]      p95 delta [95% CI]")
    rng = random.Random(241)
    at = (95 * pairs + 99) // 100 - 1
    for stage, (old, new) in samples.items():
        paired = list(zip(old, new, strict=True))
        def differences(rows):
            before, after = zip(*rows)
            return median(b - a for a, b in rows), sorted(after)[at] - sorted(before)[at]
        delta, tail = differences(paired)
        medians, tails = zip(*(differences(rng.choices(paired, k=pairs)) for _ in range(2000)))
        def interval(values):
            ordered = sorted(values)
            return f"[{ordered[50]:+.3f}, {ordered[1949]:+.3f}]"
        print(f"{stage:9} {median(old):8.3f} {median(new):9.3f}    {delta:+.3f} {interval(medians)}"
              f"    {tail:+.3f} {interval(tails)}")
