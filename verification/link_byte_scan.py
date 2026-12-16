"""Build the Lean byte comparisons in a replay's private work directory."""
import os
from pathlib import Path
import subprocess


class NativeScan:
    def __init__(self, root):
        source = root / "LinkByteScan.c"
        library = root / "LinkByteScan.so"
        subprocess.run(["lean", "-DwarningAsError=true", "-o", root / "LinkByteScan.olean",
                        "-c", source, "LinkByteScan.lean"], cwd=Path(__file__).parent, check=True)
        # Lean's interpreter needs visible symbols to call the compiled definitions.
        subprocess.run(["leanc", "-O3", "-shared", "-fPIC", "-fvisibility=default",
                        "-o", library, source], check=True)
        self.command = ["lean", f"--load-dynlib={library}", "-DwarningAsError=true", "--run"]
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(root), os.environ["LEAN_PATH"])))
