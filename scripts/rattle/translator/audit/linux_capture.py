"""Collect the existing Rust resolver's direct platform records before translation."""
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys


def option(args, name):
    ix, = [i for i, value in enumerate(args) if value == name]
    return args[ix + 1]


def setup(folder, platform, consumers, sysroot):
    wrapper = folder / "capture"
    keys = sorted(consumers)
    if not keys or not all(re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", k) for k in keys):
        raise ValueError("unexpected Rust target name")
    # Cargo uses this executable for compiler queries and unrelated packages too.
    # The unmodified compiler always sees its original arguments.
    command = shlex.join([sys.executable, "-B", str(Path(__file__).resolve()), str(folder)])
    wrapper.write_text(
        "#!/bin/bash\nset -eu\n"
        'if [[ ${2:-} == --crate-name ]]; then\n'
        '    case "${3:-}" in\n'
        f'        {"|".join(keys)}) {command} "$@" ;;\n'
        "    esac\nfi\n"
        'exec "$@"\n')
    wrapper.chmod(0o700)
    settings = {"target": platform, "consumers": consumers, "sysroot": str(sysroot)}
    (folder / "capture.json").write_text(json.dumps(settings))
    (folder / "records").mkdir()
    return wrapper


def collect(folder, args):
    config = json.loads((folder / "capture.json").read_bytes())
    if "--target" not in args or option(args, "--target") != config["target"]:
        return
    key = option(args, "--crate-name")
    source, dependency = config["consumers"][key]
    matches = [arg for arg in args if arg.endswith(".rs") and Path(arg).resolve() == Path(source).resolve()]
    libs = [arg for k, arg in zip(args, args[1:]) if k == "--extern" and arg.startswith(dependency + "=")]
    emit, = [arg for arg in args if arg.startswith("--emit=")]
    if len(matches) != 1 or len(libs) != 1 or emit != "--emit=dep-info,metadata" or "--test" in args:
        raise ValueError(f"unexpected compiler request for {key}")
    # Keep rustc's dep-info and metadata files in Cargo's hands. Inspect a
    # second time, with the same source, flags and externs, in a private folder.
    out = folder / "records" / key
    out.mkdir()
    modified = args.copy()
    option(args, "--out-dir")
    modified[args.index("--out-dir") + 1] = str(out)
    modified[args.index(emit)] = "--emit=metadata"
    cmd = [folder / "resolve", "--bald-bindings", "libc", "--sysroot", config["sysroot"], *modified]
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if result.returncode:
        sys.stderr.buffer.write(result.stderr)
        raise RuntimeError(f"failed compiler analysis of {key}")
    if result.stdout == b"unloaded\tlibc\ncomplete\tlibc\n":
        # Preserve the extern name so the sysroot copy cannot stand in for it.
        # This checks the original non-test source only.
        withheld = list(cmd)
        missing = out / "missing.rmeta"
        withheld[withheld.index(libs[0])] = f"{dependency}={missing}"
        repeated = subprocess.check_output(withheld, stderr=subprocess.PIPE)
        if missing.exists() or repeated != result.stdout:
            raise ValueError(f"dependency needed after all in {key}")
        (out / "withheld").write_bytes(repeated)
    (out / "records").write_bytes(result.stdout)
    (out / "extern").write_text(str(Path(libs[0].split("=", 1)[1]).resolve(strict=True)))


if __name__ == "__main__":
    collect(Path(sys.argv[1]), sys.argv[3:])
