"""Compare a finished x86-64 file with its inputs, for the scripts that edit small programs.

The checker is `LinkReferenceCompare`. A script's --validator option names it or another
program in the same directory, such as `LinkReferenceCaptureMain`. It reads only the command,
the current inputs and the file. Earlier links are no evidence. See
clanker-docs/system-link.md#comparing-other-linkers.
"""
from pathlib import Path
import subprocess

from static_elf_verification import require


def compare(validator, work, image, *args, reason=None, code=1, timeout=60):
    """Compare with a link of `args` in the directory `work`. Given a reason, the file has to be
    wrong for it. A file that the checker cannot handle is an error either way, unless `code` is 2."""
    tool = Path(validator).with_name("LinkReferenceCompare")
    run = subprocess.run([tool, image, *args], cwd=work, capture_output=True, text=True, timeout=timeout)
    if reason is None:
        ok = run.returncode == 0 and run.stdout.startswith("Compared ")
    else:
        ok = run.returncode == code and reason in run.stderr and (code == 2 or "unsupported" not in run.stderr)
    require(ok, f"{image}: expected {reason or 'agreement'}, exit {run.returncode}: {run.stdout}{run.stderr}")
    return (run.stdout or run.stderr).strip()
