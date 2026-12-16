#!/usr/bin/env python3
"""Drive the checked publisher with real commands and injected producer results."""

import argparse
from collections import Counter
from contextlib import contextmanager
from pathlib import Path
import select
import subprocess
import tempfile

from link_byte_scan import NativeScan

RUN = Path(__file__).with_name("LinkRun.lean")


@contextmanager
def session(linker, root, scan):
    args = [*scan.command, RUN, linker, root]
    with tempfile.TemporaryFile(mode="w+") as errors, subprocess.Popen(
        args, env=scan.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors, text=True
    ) as child:
        def submit(line):
            child.stdin.write(line + "\n")
            child.stdin.flush()
            if not select.select([child.stdout], [], [], 90)[0]:
                child.kill()
                raise TimeoutError(f"driver stalled for {line}")
            status = child.stdout.readline().strip()
            if status not in ("warm", "fresh", "preserved"):
                raise RuntimeError(f"unexpected driver reply {status!r} for {line}")
            return status

        try:
            yield submit
        except Exception as error:
            errors.seek(0)
            if details := errors.read().strip():
                error.add_note(f"Checked driver diagnostics:\n{details[-4096:]}")
            raise
        finally:
            child.stdin.close()
        if child.wait(timeout=30):
            errors.seek(0)
            raise RuntimeError(errors.read())


def native(work, linker, rows, scan):
    program = work / "ld.lld"
    program.symlink_to(linker)
    root = work / "native"
    public = root / "out"
    counts = Counter()
    with session(program, root, scan) as submit:
        for route, _, _, line in rows:
            if route == "rejected":
                before = public.read_bytes()
            result = submit(line)
            counts[result] += 1
            if route == "rejected":
                if result != "preserved" or public.read_bytes() != before:
                    raise ValueError(f"changed output after rejection: {line}")
            else:
                if result != "warm":
                    raise ValueError(f"unexpected {result} for {line}")
                # Compare the published program against the independent
                # six- or seven-word vector from the fixture generator.
                expected = (Path(line.split()[0]) / "expected").read_bytes()
                if subprocess.check_output([public], timeout=5) != expected:
                    raise ValueError(f"published program disagrees with inputs: {line}")
    print(f"Checked publication of real Rust links: {dict(counts)}", flush=True)


def controls(work, rows, scan):
    # This test producer only supplies bytes. None of its output is executed.
    producer = work / "producer"
    producer.write_text("""#!/usr/bin/env python3
import pathlib, sys
p = pathlib.Path
warm = '--incremental' in sys.argv
assert warm != ('--no-incremental' in sys.argv)
mode = 'warm' if warm else 'fresh'
with p('../../calls').open('a') as f:
    print(mode, file=f)
b = p('../../' + mode + '.bin').read_bytes()
p('out').write_bytes(b)
if not b:
    sys.exit(1)
""")
    producer.chmod(0o700)
    root = work / "injected"
    public = root / "out"
    calls = work / "calls"
    _, seed, _, first = rows[0]
    _, moved, reference, later = next(row for row in rows if row[0] in ("patch", "replace"))
    good = Path(seed).read_bytes()
    new = Path(moved).read_bytes()
    fresh = Path(reference).read_bytes()
    with session(producer, root, scan) as submit:
        def attempt(line, warm, cold, expect, output, routes):
            calls.write_text("")
            (work / "warm.bin").write_bytes(warm)
            (work / "fresh.bin").write_bytes(cold)
            prior = public.stat() if public.exists() else None
            result = submit(line)
            if result != expect or calls.read_text().split() != routes:
                raise ValueError(f"wrong retry path {result} {calls.read_text()!r}")
            if (public.read_bytes() if public.exists() else None) != output:
                raise ValueError("incorrect publication")
            if prior and result == "preserved" and public.stat().st_ino != prior.st_ino:
                raise ValueError("refusal replaced the output inode")

        both = ["warm", "fresh"]
        attempt(first, b"bad", b"", "preserved", None, both)
        attempt(first, good, b"bad", "warm", good, ["warm"])
        attempt(later, good, b"bad", "preserved", good, both)
        attempt(later, good, fresh, "fresh", fresh, both)
        attempt(later, b"", fresh, "fresh", fresh, both)
        attempt(later, new, b"", "warm", new, ["warm"])
        attempt(first, b"", new, "preserved", new, both)
        attempt(first + " --unknown", good, good, "preserved", new, [])
        # A script outside the supported grammar must never reach the
        # producer, even if it could return an otherwise valid result.
        script = work / "malformed"
        script.mkdir()
        for name in Path(first.split()[0]).glob("*.o"):
            (script / name).write_bytes(name.read_bytes())
        (script / "extra.ld").write_text("setting = 0; extra = 1;\n")
        attempt(f"{script} {first.split(' ', 1)[1]} -T extra.ld", good, good, "preserved", new, [])
        # Block the temporary write before the single public rename.
        (root / "next").mkdir()
        attempt(first, good, good, "preserved", new, ["warm"])
    print("Checked refusal, stale success, fresh retry, producer failure and staging failure.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", required=True, type=Path)
    cli.add_argument("manifest", type=Path)
    args = cli.parse_args()
    rows = [line.split(" ", 3) for line in args.manifest.read_text().splitlines()]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        scan = NativeScan(work)
        controls(work, rows, scan)
        native(work, args.linker.resolve(strict=True), rows, scan)


if __name__ == "__main__":
    main()
