"""Compare the record that a chain of patches leaves with the one that a full link makes.

A patch rests on what the cache says of the output it changes. After a patch, that is what the patch left there.
PlanPatch.lean assumes that it describes the output. This edits real objects at random, as patched_link.py does, and after each patch
compares every value of each object's patch record with the record of a full link of the same inputs, if both links
gave the same file. Any difference that STALE does not explain is an error.
"""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import patched_link
from link_placement import blobs
from link_probe import build_probe

PROBE = Path(__file__).with_name("patched_record.rs")
# What a patch may leave as it was, and why that misleads no later one.
STALE = {
    "absent_size": "no bytes of the section are in the output. Its hash is new, and a size that differs is never taken for no change",
    "absent_window_hash": "a group member that is not in the output is skipped whatever its hashes are",
    "branch_hash": "a patch is refused if it changes and the link follows branches. Nothing else reads it",
    "jobs": "the size that the full link gave a section. A later patch only asks for its slot",
}
CRATES = {"bald_input_cache_fingerprint", "bald_input_types", "bald_input_window_proof"}


class Session(patched_link.Session):
    """`tallies` counts the values that differ, and `examples` has the first edits that led to each."""

    def compare(self, probe, tallies, examples):
        warm, cold = ({key.rsplit(b"/", 1)[-1]: blob for key, _, _, blob in blobs((self.work / f"{side}.cache").read_bytes())
                       if key.startswith(b"../")} for side in ("warm", "cold"))
        if warm.keys() != cold.keys():
            tallies["entries"] += 1
            examples.setdefault("entries", str(self.log[-6:]))
            return
        frames = b"".join(struct.pack("<Q", len(b)) + b for key in warm for b in (warm[key], cold[key]))
        lines = subprocess.run([probe], input=frames, stdout=subprocess.PIPE, check=True).stdout.decode().splitlines()
        for key, line in zip(warm, lines, strict=True):
            for name in line.split():
                value, _, section = name.partition(":")
                tallies[value] += 1
                examples.setdefault(value, f"{key.decode()} {section}: {self.log[-6:]}\n    {' '.join(self.command[1:24])}")


def chain(session, steps, probe, tallies, examples):
    """Edits in a row that aim at the last changed relocation table more often than chance would."""
    r = session.r
    session.write(session.clean)
    if session.link("warm")[0] == "refused":
        return
    objects = dict(session.clean)
    target = None
    for _ in range(steps):
        name = target[0] if target else r.choice(list(objects))
        o = patched_link.Object(objects[name])
        if target and r.random() < .8:
            # Now the bytes of the section whose relocations changed.
            i = target[1]
            at = r.randrange(len(o.bodies[i]))
            o.bodies[i][at] = r.randrange(256)
            edit = f"then {o.names[i]}+{at:#x}"
            target = None
        elif r.random() < .2:
            i = r.choice([i for i in range(len(o.headers)) if o.kind(i) == 4 and o.bodies[i]])
            rows, k = o.bodies[i], r.randrange(len(o.bodies[i])//24)
            section = patched_link.half(o.headers[i], 44)
            if r.random() < .5:
                struct.pack_into("<q", rows, 24*k+16, struct.unpack_from("<q", rows, 24*k+16)[0]+r.choice([1, -1, 4, 64]))
            else:
                # Another symbol for the same field.
                struct.pack_into("<I", rows, 24*k+12, patched_link.half(rows, 24*r.randrange(len(rows)//24)+12))
            edit = f"relocation {k} of {o.names[section]}"
            target = (name, section) if o.bodies[section] else None
        elif r.random() < .15:
            o, edit, target = patched_link.Object(session.clean[name]), "the first version", None
        else:
            edit = patched_link.mutate(o, r)
            if edit is None:
                continue
        previous, objects = objects, {**objects, name: o.raw()}
        session.log.append(f"{name}: {edit}")
        session.write(objects)
        (route, warm), (_, cold) = session.link("warm"), session.link("cold")
        tallies[f"{route} links"] += 1
        if warm is None or cold is None:
            # Go on from the last inputs that link.
            session.log.pop()
            objects, target = previous, None
            session.write(objects)
            session.forget("warm")
            session.link("warm")
        elif route in ("patch", "null") and warm == cold:
            tallies["compared"] += 1
            session.compare(probe, tallies, examples)
        elif route == "replace":
            # This route has its own record. Start again.
            session.forget("warm")
            session.link("warm")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=20)
    parser.add_argument("--steps", type=int, default=30)
    args = parser.parse_args()
    tallies, examples = Counter(), {}
    with tempfile.TemporaryDirectory(prefix="patched-record-") as folder:
        probe = Path(folder) / "probe"
        build_probe(PROBE, probe, CRATES)
        objects = patched_link.compile_all(Path(folder))
        for seed in range(args.first, args.first + args.programs):
            work = Path(folder) / str(seed)
            work.mkdir()
            chain(Session(seed, args.linker.resolve(), objects, work), args.steps, probe, tallies, examples)
            shutil.rmtree(work)
    if wrong := [f"{value}: {example}" for value, example in examples.items() if value not in STALE]:
        raise SystemExit("\n".join(["a patch left another record than a full link", *wrong]))
    if tallies["patch links"] < args.programs:
        raise SystemExit(f"too few patches: {dict(tallies)}")
    print(f"{args.programs} programs: {dict(tallies)}. Each record is the one of a full link, but for {', '.join(STALE)}.")


if __name__ == "__main__":
    main()
