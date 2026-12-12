"""Keep application and rustc driver links replayable after their builds finish."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

import bench_env


def absolute_path(value: str) -> Path:
    return Path(value).expanduser().absolute()


def write_shims(bin_dir, cc, invoke):
    linker, driver = bin_dir / "ld.lld", bin_dir / "cc"
    linker.write_text(f'#!/bin/sh\nexec {shlex.join(invoke)} "$@"\n')
    driver.write_text(f'#!/bin/sh\nexec {shlex.quote(str(cc))} "$@" {shlex.quote(f"--ld-path={linker}")}\n')
    for path in (linker, driver):
        path.chmod(0o755)
    return linker, driver


def record_link(work_dir, args, output_index, *, digits, indent, keep_interpreter=False, **metadata):
    link_dir = Path(tempfile.mkdtemp(prefix="link-", dir=work_dir))
    (link_dir / "inputs").mkdir()
    replay, kept = args.copy(), {}
    for index, arg in enumerate(args):
        if index == output_index:
            continue
        if keep_interpreter:
            # The interpreter path is written into the output, not read:
            # a copy under the work directory would only make the saved
            # workload's output unrunnable once that directory is gone.
            interpreter = index > 0 and args[index - 1] in ("-dynamic-linker", "--dynamic-linker", "-I")
            if interpreter or arg.startswith("--dynamic-linker="):
                continue
        prefix, separator, value = "", "", arg
        if arg.startswith("-"):
            prefix, separator, value = arg.partition("=")
        path = Path(value if separator else arg)
        if not path.is_file():
            continue
        original = path.resolve()
        if original not in kept:
            saved = link_dir / "inputs" / f"{index:0{digits}d}-{path.name}"
            try:
                os.link(original, saved)
            except OSError:
                shutil.copy2(original, saved)
            kept[original] = saved
        replay[index] = prefix + separator + str(kept[original])
    (link_dir / "link.json").write_text(json.dumps({
        "cwd": os.getcwd(), "output_index": output_index,
        "original_argv": args, "replay_argv": replay, **metadata,
    }, indent=indent) + "\n")


@contextmanager
def wild_save(args, record, name):
    """Publish one run-with tree after the caller has checked the output."""
    if args.output_dir.exists():
        raise SystemExit(f"{args.output_dir} already exists")
    argv = record["replay_argv"].copy()
    with tempfile.TemporaryDirectory(dir=args.output_dir.parent) as scratch:
        output = Path(scratch) / name
        argv[record["output_index"]] = str(output)
        env = dict(bench_env.cold_link_environment(), WILD_SAVE_BASE=f"{scratch}/save")
        subprocess.run([str(args.wild), *argv], cwd=record["cwd"], env=env, check=True)
        saves = sorted(Path(scratch, "save").iterdir())
        if len(saves) != 1 or not (saves[0] / "run-with").is_file():
            raise SystemExit(f"{args.wild} saved {len(saves)} links, expected one run-with")
        yield output
        saves[0].rename(args.output_dir)
