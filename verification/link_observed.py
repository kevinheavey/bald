"""Capture the production call results and input stream of each warm command."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_history import History, Trace, movement, selection, config, stale, winners
from link_observed_build import build
from link_moving import moving
from link_rooms import check as check_rooms
from link_observe import check_insertions, instrument
from link_observe_failures import check_failures

HERE = Path(__file__).resolve().parent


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
        for path in self.work.glob("obs-unit-*"):
            path.unlink()
        result = super().invoke(args, True)
        self.observations = result.stderr.splitlines()
        self.trace.allocations.extend(s for s in self.observations if s.startswith("BALD_ROOM "))
        rows = [s.removeprefix("BALD_OBS ") for s in self.observations if s.startswith("BALD_OBS ")]
        if not rows:
            raise ValueError(f"missing observation: {result.stderr}")
        (self.work / "observed").write_text("\n".join(rows) + "\n")
        return result


class Capture(Trace):
    def __init__(self, root):
        super().__init__(root)
        self.allocations = []

    def inputs(self, work, snap, paths, argv):
        (work / "observed").rename(snap / "observed")
        for path in work.glob("obs-unit-*"):
            path.rename(snap / path.name)
        super().inputs(work, snap, paths, argv)


def capture(root, linker, observer):
    trace = Capture(root / "images")
    for test in (movement, selection, config, stale, winners):
        h = Observed(root / test.__name__, linker, observer, trace)
        if test is winners:
            test(h, 2)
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
    args = cli.parse_args()
    check_insertions()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        observer = build(root, instrument)
        check_failures(observer)
        linker = args.linker.resolve(strict=True)
        links, allocations = capture(root, linker, observer)
        compare(links, args.baseline)
        table = Observed(root / "table", linker, observer, Capture(root / "table-observed"))
        links.extend(moving(root, linker, table, compare))
        check_rooms(allocations + table.trace.allocations)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkObservedReplay.lean"],
                       input="\n".join(links) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
