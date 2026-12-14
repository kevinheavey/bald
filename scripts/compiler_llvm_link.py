"""CMake executable link launcher. Preserve Clang argv for exact object replay."""

import json
import os
from pathlib import Path
import sys

if __name__ == "__main__":
    reference, driver, *args = sys.argv[1:]
    output = Path(args[args.index("-o") + 1]).absolute()
    record = Path(str(output) + ".link.json")
    record.write_text(json.dumps({"driver": driver, "args": args, "cwd": os.getcwd()}))
    os.execv(driver, [driver, f"--ld-path={reference}", *args])
