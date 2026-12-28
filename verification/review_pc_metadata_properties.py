"""Review exact GNU property pin drift without updating or accepting a pin.

Run python3 verification/review_pc_metadata_properties.py BASE CANDIDATE
with fresh checked/ and unchecked/ folders from driver_pc_metadata.py's
emit_mir loop under each root (keep the folders outside the checkout).
For each checkout, set OUT and CARGO_TARGET_DIR to separate fresh absolute
directories, then run from its root in Bash with the pinned toolchain:

    set -e
    unset BALD_MIR_DIR
    export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
    for mode in checked unchecked; do
        flag=true
        if [[ $mode == unchecked ]]; then flag=false; fi
        export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$flag CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$flag
        mkdir -p "$OUT/$mode"
        for crate in elf-types args-elf gnu-property-metadata gnu-properties layout-bin-attrs; do
            python3 verification/proof_mir.py "bald-$crate" "$OUT/$mode/bald-$crate.mir"
        done
    done

Use the verifier at the audited revision. Success describes the differences
in its selected MIR only. Review the Rust diff and rerun normal verification
after any pin update.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re

from driver_pc_metadata_properties import PINS, read
from proof_mir import check


# Only these derived impl headers in the pinned rustc format. In particular
# do not search for locations within type names, closures or string literals.
SIGNATURES = {
    "cet": "default() -> CetOptions {",
    "report": "default() -> CetReport {",
    "eq": "eq(_1: &CetReport, _2: &CetReport) -> bool {",
}
SOURCE = "crates/bald-args-elf/src/lib.rs"
SPAN = re.compile(r"([1-9][0-9]{0,9}):([1-9][0-9]{0,9}): \1:([1-9][0-9]{0,9})")


def location(name, header):
    prefix = f"fn <impl at {SOURCE}:"
    suffix = ">::" + SIGNATURES[name]
    if header.startswith(prefix) and header.endswith(suffix):
        span = header[len(prefix):-len(suffix)]
        match = SPAN.fullmatch(span)
        if match:
            line, start, end = map(int, match.groups())
            if start < end and max(line, end) < 2**32:
                return span, end - start
    raise ValueError(f"{name}: unrecognized derived impl header")


def compare(before, after):
    old, constants = before
    new, current = after
    check(list(constants.items()) == list(current.items()), "ELF constants changed")
    check(list(old) == list(new), "selected MIR names or order changed")
    moves = []
    for name, body in old.items():
        if body == new[name]:
            continue
        header, _, rest = body.partition("\n")
        changed, _, tail = new[name].partition("\n")
        check(name in SIGNATURES and rest == tail, f"{name}: MIR changed beyond CET headers")
        start, width = location(name, header)
        finish, size = location(name, changed)
        check(width == size, f"{name}: derive token width changed")
        moves.append(f"{name} {SOURCE}:{start} -> {finish}")
    return moves


def digest(functions):
    return sha256("\n".join(functions.values()).encode()).hexdigest()


def review(base, candidate):
    reports = []
    for mode, pin in PINS.items():
        before = read(base / mode)
        check(digest(before[0]) == pin, f"{mode}: baseline does not match audited pin")
        after = read(candidate / mode)
        moves = compare(before, after)
        reports.append(f"{mode} {pin} -> {digest(after[0])}")
        reports.extend(moves or ["identical selected MIR"])
    return "\n".join(reports)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    try:
        print(review(args.base, args.candidate))
    except (OSError, ValueError, StopIteration) as error:
        parser.error(f"manual MIR review required: {str(error) or 'missing selected body'}")
