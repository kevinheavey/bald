"""Keep Cargo's source mtimes across Windows runners for byte-identical inputs."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def main() -> None:
    manifest = Path(sys.argv[1])
    previous = json.loads(manifest.read_bytes()) if manifest.exists() else {}
    current = {}
    reused = 0
    # Hash checkout bytes, including any line-ending conversion. Never replace
    # checkout contents with sources from the build artifact.
    for name in subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0"):
        if not name:
            continue
        path = Path(name)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        stat = path.stat()
        mtime = stat.st_mtime_ns
        if name in previous and previous[name][0] == digest:
            mtime = previous[name][1]
            os.utime(path, ns=(stat.st_atime_ns, mtime))
            reused += 1
        current[name] = (digest, mtime)
    print(f"Reused timestamps for {reused} of {len(current)} tracked files")
    manifest.write_text(json.dumps(current), encoding="utf-8")


if __name__ == "__main__":
    main()
