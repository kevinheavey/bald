"""Compile glibc's waiter against a controlled thread list and real Linux futexes."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

PIN = "4fb5dd77d9ff471e45d0801095f3fd6580267390c172d6785f5af0a8b458815c"


def main(path):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("expected glibc-2.41 sysdeps/nptl/dl-thread_gscope_wait.c")
    src = data.decode()
    body = src[src.index("void\n__thread_gscope_wait"):]
    harness = Path(__file__).with_suffix(".c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "futex"
        subprocess.run(["cc", "-pthread", "-O2", "-Wall", "-Werror", "-x", "c", "-", "-o", exe],
                       input=harness.replace("/* WAIT_BODY */", body), text=True, check=True)
        traces = subprocess.check_output([exe], timeout=15)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynFutexReplay.lean"],
                   input=traces, check=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
