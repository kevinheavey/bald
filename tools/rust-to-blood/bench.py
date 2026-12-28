#!/usr/bin/env python3
"""Compare a crate's benchmark in Rust and Blood.

    bench.py CRATE BENCH [--rounds N] CASE...

A case is the benchmark's arguments, separated by commas. Each round runs
both programs, in alternating order. All output other than the time must be
the same. Run check.py on the crate first: it builds the Blood program.
"""
import argparse
import json
import re
import statistics
import sys

from check import BALD, ENV, OUT, run


def rust_program(crate, bench):
    # Bald's own release settings.
    done = run(["cargo", "bench", "--no-run", "--profile", "release", "-p", crate, "--bench", bench, "--message-format=json"], 3600, cwd=BALD)
    for line in done.stdout.splitlines():
        message = json.loads(line)
        if message.get("executable") and message["target"]["name"] == bench:
            return message["executable"]
    sys.exit(done.stderr[-3000:])


def split(output):
    """The times in nanoseconds, and the output without them."""
    times = [float(n) for n in re.findall(r'(?:"ns"\s*:\s*|\bns=)([0-9.]+)', output)]
    return times, re.sub(r'("ns"\s*:\s*|\bns=)[0-9.]+', r"\1", output)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("crate")
    parser.add_argument("bench")
    parser.add_argument("cases", nargs="+")
    args = parser.parse_args()
    programs = {
        "rust": [rust_program(args.crate, args.bench)],
        "blood": [OUT / args.crate / "program", f"bench_{args.bench.replace('-', '_')}::main"],
    }
    failed = False
    for case in args.cases:
        arguments = case.split(",") if case else []
        times, outputs = {"rust": [], "blood": []}, {}
        for i in range(args.rounds):
            for side in sorted(programs, reverse=i % 2 == 0):
                done = run(programs[side] + arguments, 300, env=ENV, cwd=BALD / "crates" / args.crate)
                found, rest = split(done.stdout)
                times[side].append(sum(found))
                outputs.setdefault(side, set()).add((done.returncode, rest))
        same = outputs["rust"] == outputs["blood"] and len(outputs["rust"]) == 1 and next(iter(outputs["rust"]))[0] == 0
        failed |= not same
        rust, blood = (statistics.median(times[s]) for s in ("rust", "blood"))
        ratio = f"{blood / rust:5.2f}x" if rust else "  ?  "
        spread = " ".join(f"{(max(t) - min(t)) / statistics.median(t):.0%}" if rust else "?" for t in (times["rust"], times["blood"]))
        print(f"{ratio} {'same output' if same else 'DIFFERENT OUTPUT'}  rust {rust / 1e6:.2f} ms  blood {blood / 1e6:.2f} ms  spread {spread}  {case}", flush=True)
        if not same:
            print(outputs)
    sys.exit(failed)


if __name__ == "__main__":
    main()
