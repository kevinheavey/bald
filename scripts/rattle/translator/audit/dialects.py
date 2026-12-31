"""Run a stock Rattle MIR control against the staged library interfaces."""
import re
import subprocess

from verified import WORKSPACE


def check_mir(root, name, edition, *, features=(), reject=None):
    libraries = "core,os,access,heap,global,alloc,std"
    output = root.parent / (name + ".mir")
    if output.exists():
        raise ValueError("MIR control requires a fresh directory")
    args = [WORKSPACE / "build/rattle", "mir", "--library-crates", libraries, "--threads", "1",
            "--crate-name", name, "--edition", f"{name}/{edition}", "--no-debug-assertions", name]
    for lib in libraries.split(","):
        base = WORKSPACE / "bazel-bin/library" / lib / lib
        args.extend(["--interface", base.with_suffix(".rti"), "--codegen-interface", base.with_suffix(".rtc")])
    for feature in features:
        args.extend(["--feature", f"{name}/{feature}"])
    proc = subprocess.run([*args, "--output", output, root], capture_output=True, text=True)
    errors = [e.partition(", since ")[0] for e in re.findall(r"^error: (.*)$", proc.stderr, re.M)]
    if reject is None:
        if proc.returncode or errors or not output.is_file() or not output.stat().st_size:
            raise RuntimeError((root.parent.name, proc.stderr))
    else:
        file, messages = reject
        if (proc.returncode != 1 or not errors or output.exists()
                or (str(root.parent / file) + ":") not in proc.stderr
                or sum(messages.values()) != len(errors)
                or any(sum(part in e for e in errors) != count for part, count in messages.items())
                or any(sum(part in e for part in messages) != 1 for e in errors)):
            raise RuntimeError((root.parent.name, proc.stderr))
