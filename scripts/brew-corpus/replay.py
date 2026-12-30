#!/usr/bin/env python3
"""Link recorded Homebrew links again, and compare with what Apple's ld made. Needs macOS on Apple silicon. See README.md.

  replay.py --linker bald=target/release/ld64.lld fmt curl     # all formulae if none is named"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

import dataset
import machine
from corpus_store import fresh

# A linker may choose these. Apple's own must give all of them again.
OWN_CHOICE = ("section_sizes", "sections", "commands", "protections")


def shown(before, now):
    """Two values of a fact. Of two lists only what the other does not have, if that is the difference."""
    if isinstance(before, list) and isinstance(now, list):
        gone, new = [x for x in before if x not in now], [x for x in now if x not in before]
        if gone or new:
            return {"only before": gone, "only now": new}
    return [before, now]


def problems(unit, link, name, linker, work, plain, exact):
    code, text, output = machine.link_again(link, linker, work, lambda sha: plain/sha)
    if code != 0:
        return [f"failed: {code}, {text[-500:]}"]
    now = machine.facts(output)
    other = machine.differences({key: value for key, value in link["apple"].items() if key != "bytes"}, now)
    return [f"other {key}: {json.dumps(shown(*value))[:400]}" for key, value in other.items() if exact or key not in OWN_CHOICE]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--linker", action="append", default=[], metavar="NAME=PATH", help="a program that takes ld's options")
    parser.add_argument("--apple", action="store_true", help="also link with this machine's ld, which must give what was recorded")
    parser.add_argument("--config", action="append", choices=dataset.CONFIGS, default=[])
    parser.add_argument("--from", dest="place", type=Path, help="a directory with the dataset (default: the pinned revision on Hugging Face)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--out", type=Path, help="write a JSON list of the differences")
    parser.add_argument("formulae", nargs="*")
    args = parser.parse_args()
    linkers = [(name, os.path.abspath(path), False) for name, path in (word.split("=", 1) for word in args.linker)]
    if args.apple:
        linkers.append(("apple", machine.output_of(["xcrun", "-f", "ld"]), True))
    if not linkers:
        parser.error("name a linker, or --apple")
    units = dataset.fetch(args.formulae, args.config, args.place)
    # Apple's files are not in the dataset. Those of this machine can have another version.
    lacking, changed = set(), set()
    for unit in units:
        for name, (size, _) in unit["apple"].items():
            if not os.path.exists(name):
                lacking.add(name)
            elif os.path.getsize(name) != size:
                changed.add(name)
    if changed:
        print(f"{len(changed)} of Apple's files have another version here than on the original machine, which can change results")
    plain = fresh(dataset.ROOT/"work"/"plain")
    needed = sorted({sha for unit in units for link in unit["links"] for sha in link["files"].values()})
    (plain/"names").write_text("".join(f"{dataset.blob(sha)}\n" for sha in needed))
    subprocess.run(["zstd", "-dqf", "-T0", f"--output-dir-flat={plain}", "--filelist", plain/"names"], check=True)
    rows, count, skipped = [], {name: 0 for name, *_ in linkers}, 0

    def one(numbered):
        number, unit, link = numbered
        if not lacking.isdisjoint(link["system"]):
            return None
        work = dataset.ROOT/"work"/f"replay.{number}"
        found = [(name, unit, link, problems(unit, link, name, path, work, plain, exact)) for name, path, exact in linkers]
        fresh(work).rmdir()
        return found
    with ThreadPoolExecutor(args.jobs) as pool:
        for found in pool.map(one, [(number, *pair) for number, pair in enumerate((unit, link) for unit in units for link in unit["links"])]):
            skipped += found is None
            for name, unit, link, wrong in found or ():
                count[name] += 1
                if wrong:
                    rows.append(dict(linker=name, config=unit["config"], formula=unit["formula"], id=link["id"], output=link["output"], problems=wrong))
                    print(f"{name} {unit['config']} {unit['formula']} {link['output']}: {'; '.join(wrong)[:700]}")
    for name, total in count.items():
        print(f"{name}: {total} links, {sum(row['linker'] == name for row in rows)} with differences")
    if skipped:
        print(f"{skipped} links were not repeated: this machine lacks {', '.join(sorted(lacking)[:3])}")
    if args.out:
        args.out.write_text(json.dumps(rows, indent=1))
    if any(row["linker"] == "apple" for row in rows) or not any(count.values()):
        sys.exit("Apple's ld did not give what was recorded" if any(count.values()) else "nothing was repeated")


if __name__ == "__main__":
    main()
