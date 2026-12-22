"""Capture the production call results and input stream of each warm command."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_arch_frame_history import frame_history
from link_byte_scan import NativeScan
from link_history import History, Trace, movement, selection, config, stale, winners
from link_observed_build import build
from link_discovery import chronology
from link_moving import moving
from link_patch_history import windows
from link_parallel_history import parallel
from link_mixed_history import mixed
from link_decision_history import decisions
from link_relax_history import relaxed
from link_sections_history import sections
from link_folds import check as check_folds
from link_rooms import check as check_rooms
from link_runtime_guard import check as check_runtime
import link_stores
from lean_replay import lean_command
from link_observe import check_insertions, instrument
from link_observe_failures import check_failures

HERE = Path(__file__).resolve().parent


def captures(work):
    for pattern in ("obs-unit-*", "obs-pin-*", "obs-stores-*", "obs-patch-*"):
        yield from work.glob(pattern)


class Observed(History):
    def __init__(self, work, linker, observer, trace):
        super().__init__(work, observer, trace)
        (work / "reference").mkdir()
        (work / "reference/ld.lld").symlink_to(linker)

    def program(self, warm):
        return super().program(warm) if warm else self.work / "reference/ld.lld"

    def invoke(self, args, warm):
        if not warm:
            return super().invoke(args, False)
        for path in captures(self.work):
            path.unlink()
        result = super().invoke(args, True)
        self.observations = result.stderr.splitlines()
        queues = [s for s in self.observations if s.startswith("BALD_QUEUE ")]
        if len(queues) != int((self.work / "obs-stores-queue").is_file()):
            raise ValueError("inconsistent mapped queue captures")
        patches = [s for s in self.observations if s.startswith("BALD_PATCH ")]
        if len(patches) != int((self.work / "obs-patch-plan").is_file()):
            raise ValueError("inconsistent in-place patch captures")
        self.trace.allocations.extend(s for s in self.observations if s.startswith("BALD_ROOM "))
        rows = [s.removeprefix("BALD_OBS ") for s in self.observations if s.startswith("BALD_OBS ")]
        if not rows:
            raise ValueError(f"missing observation: {result.stderr}")
        order = [s.removeprefix("BALD_ORDER ") for s in self.observations if s.startswith("BALD_ORDER ")]
        pins = [s for s in self.observations if s.startswith("BALD_PIN ")]
        (self.work / "pins").write_text("".join(s + "\n" for s in pins))
        (self.work / "order").write_text("".join(s + "\n" for s in order))
        (self.work / "observed").write_text("\n".join(rows) + "\n")
        return result


class Capture(Trace):
    def __init__(self, root):
        super().__init__(root)
        self.allocations = []

    def inputs(self, work, snap, paths, argv):
        (work / "order").rename(snap / "order")
        (work / "observed").rename(snap / "observed")
        (work / "pins").rename(snap / "pins")
        for path in captures(work):
            path.rename(snap / path.name)
        super().inputs(work, snap, paths, argv)


def capture(root, linker, observer, triples=False):
    trace = Capture(root / "images")
    for test in (movement, selection, config, stale, winners):
        h = Observed(root / test.__name__, linker, observer, trace)
        if test is winners:
            test(h, 3 if triples else 2)
        else:
            test(h)
    return trace.links, trace.allocations


def compare(links, baseline):
    for index, (row, original) in enumerate(zip(links, baseline.read_text().splitlines(), strict=True)):
        route, warm, fresh, folder, *argv = row.split()
        expected, before, after, saved, *args = original.split()
        if route != expected or argv != args:
            raise ValueError(f"observer changed route or command at {index}")
        for path, prior in ((warm, before), (fresh, after)):
            if Path(path).read_bytes() != Path(prior).read_bytes():
                raise ValueError(f"observer changed executable at {index}")
        files = [name for name in argv if name.endswith((".o", ".a", ".ld"))]
        if route != "rejected":
            files.append("dependencies")
        for name in files:
            if (Path(folder) / name).read_bytes() != (Path(saved) / name).read_bytes():
                raise ValueError(f"observer changed {name} at {index}")
    print(f"Matched ordinary commands, inputs, routes and output bytes on {len(links)} invocations", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", type=Path, required=True)
    cli.add_argument("--baseline", type=Path, required=True)
    cli.add_argument("--triples", action="store_true", help="use with a link_history.py --triples baseline")
    cli.add_argument("--parallel", action="store_true", help="also replay 4 MiB patches on one and four workers")
    args = cli.parse_args()
    check_insertions()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        observer = build(root, instrument)
        check_failures(observer)
        linker = args.linker.resolve(strict=True)
        if args.parallel:
            parallel(root / "parallel", linker, observer)
            mixed(root / "mixed", linker, observer)
        sampled = Observed(root / "decision", linker, observer, Capture(root / "decision-observed"))
        decisions(root, linker, sampled, compare)
        relaxed(root, linker, observer)
        frame_history(root, linker, observer)
        chronology(root / "archive", linker, observer, args.baseline)
        scan = NativeScan(root)
        check_folds(root / "folds", linker, observer, scan)
        links, allocations = capture(root, linker, observer, args.triples)
        compare(links, args.baseline)
        check_runtime(root / "runtime", links)
        whole = Observed(root / "sections", linker, observer, Capture(root / "sections-observed"))
        sections(root, linker, whole, compare, links[0])
        table = Observed(root / "table", linker, observer, Capture(root / "table-observed"))
        links.extend(moving(root, linker, table, compare))
        check_rooms(allocations + table.trace.allocations)
        callers = Observed(root / "callers", linker, observer, Capture(root / "caller-observed"))
        links.extend(windows(root, linker, callers, compare))
        link_stores.check(links, scan)
        history = "\n".join(links) + "\n"
        subprocess.run(lean_command("LinkObservedReplay"), input=history, text=True, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkPinsReplay.lean"],
                       input=history, text=True, check=True)


if __name__ == "__main__":
    main()
