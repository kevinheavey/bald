"""Cold relocation grid scheduling and result persistence shared by ELF and COFF."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
import shutil
import time


SLOW_CELL_SECONDS = 2


def merge_parts(arch, directories, expected, results, **required_metadata):
    """Reassemble disjoint CI runs in catalog order."""
    rows = {}
    parts = []
    provenance = None
    for directory in directories:
        meta = json.loads((directory / f"{arch}.meta.json").read_text())
        part = {k: meta.pop(k) for k in ("filter", "cells", "jobs", "seconds")}
        if (meta["arch"] != arch or not meta.pop("partial", False)
                or any(meta.get(k) != v for k, v in required_metadata.items())):
            raise SystemExit(f"{directory}: expected a partial {arch} grid")
        if provenance is not None and meta != provenance:
            raise SystemExit(f"{directory}: grid inputs or tool versions differ between workers")
        provenance = meta
        with (directory / f"{arch}.jsonl").open() as stream:
            count = 0
            for line in stream:
                cell = json.loads(line)["id"]
                if cell in rows:
                    raise SystemExit(f"{directory}: duplicate grid case {cell}")
                rows[cell] = line
                count += 1
        if count != part["cells"]:
            raise SystemExit(f"{directory}: expected {part['cells']} cases, found {count}")
        parts.append(part)

    missing = set(expected) - rows.keys()
    extra = rows.keys() - set(expected)
    if missing or extra:
        raise SystemExit(f"{arch}: {len(missing)} missing and {len(extra)} unexpected cases")
    with (results / f"{arch}.jsonl").open("w") as out:
        out.writelines(rows[cell] for cell in expected)
    # The workers ran concurrently. Record the longest sweep and total slots.
    meta = dict(provenance, cells=len(rows), filter=None, parts=parts,
                seconds=max(p["seconds"] for p in parts), jobs=sum(p["jobs"] for p in parts))
    (results / f"{arch}.meta.json").write_text(json.dumps(meta, indent=1))


def overlap_slow_cells(executor, run_cell, cells, jobs):
    """Keep up to jobs ordinary cases running while older cases finish."""
    pending = {}
    index = 0
    while index < len(cells) or pending:
        now = time.monotonic()
        fresh = sum(deadline > now for deadline in pending.values())
        slots = min(jobs - fresh, 2 * jobs - len(pending), len(cells) - index)
        for cell in cells[index:index + slots]:
            pending[executor.submit(run_cell, cell)] = now + SLOW_CELL_SECONDS
        index += slots

        # Wake as soon as a case finishes or qualifies for a spare slot.
        timeout = None
        if index < len(cells) and len(pending) < 2 * jobs:
            next_deadline = min(t for t in pending.values() if t > now)
            timeout = max(0, next_deadline - time.monotonic())
        done, _ = wait(pending, timeout=timeout, return_when=FIRST_COMPLETED)
        for future in done:
            del pending[future]
            yield future.result()


def run_cells(ctx, arch, cells, args, path, meta_path, snapshot, *,
              all_cells, load_results, tool_metadata, progress_every):
    shutil.rmtree(ctx.work, ignore_errors=True)
    os.makedirs(ctx.work)
    started = time.time()
    partial = bool(args.filter or args.limit)
    records = {}
    if partial:
        # Preserve results for untouched cells that still exist in the grid.
        valid = {cell["id"] for cell in all_cells()}
        records = {rec["id"]: rec for rec in load_results() if rec["id"] in valid}

    overlap = getattr(args, "overlap_slow", False)

    def run_cell(cell):
        return ctx.do_cell(cell, args.keep)

    with ThreadPoolExecutor(args.jobs * (2 if overlap else 1)) as executor:
        if overlap:
            # Reserve positions in catalog order before collecting out of order.
            for cell in cells:
                records.setdefault(cell["id"], None)
            completed = overlap_slow_cells(executor, run_cell, cells, args.jobs)
        else:
            completed = executor.map(run_cell, cells)
        for n, rec in enumerate(completed, 1):
            records[rec["id"]] = rec
            if n % progress_every == 0:
                print(f"{arch}: {n}/{len(cells)} {time.time() - started:.0f}s", flush=True)
    with open(path + ".tmp", "w") as out:
        for rec in records.values():
            out.write(json.dumps(rec, separators=(",", ":")) + "\n")
    os.replace(path + ".tmp", path)

    elapsed = time.time() - started
    meta = dict(snapshot, arch=arch, cells=len(cells), seconds=round(elapsed), jobs=args.jobs,
                filter=args.filter, **tool_metadata())
    if overlap:
        meta["overlap_slow"] = True
    if partial:
        meta["partial"] = True
    with open(meta_path, "w") as out:
        json.dump(meta, out, indent=1)
    print(f"{arch}: {len(cells)} cells in {elapsed:.0f}s")
    if not args.keep:
        shutil.rmtree(ctx.work, ignore_errors=True)


def add_cold_parsers(subparsers, *, elf=False):
    run = subparsers.add_parser("run")
    report = subparsers.add_parser("report")
    for parser in (run, report):
        parser.add_argument("--fail-on-untriaged", action="store_true")
        parser.add_argument("--arch")
        if parser is run:
            parser.add_argument("--jobs", type=int, default=os.cpu_count())
            parser.add_argument("--filter")
            parser.add_argument("--limit", type=int)
            parser.add_argument("--keep", action="store_true")
            if elf:
                parser.add_argument("--overlap-slow", action="store_true",
                                    help="start a spare case for each case over two seconds old, "
                                         "up to twice --jobs in flight")
        parser.add_argument("-v", "--verbose", action="store_true")
        if elf:
            parser.add_argument("--options", default="none")
    subparsers.add_parser("one").add_argument("id")
    listing = subparsers.add_parser("list")
    listing.add_argument("--arch")
    listing.add_argument("--filter")
    if elf:
        listing.add_argument("--options", default="none")
