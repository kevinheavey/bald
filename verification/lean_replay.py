"""Run the proof script's fresh executable or interpret a standalone replay."""
import os
from pathlib import Path


def lean_command(name):
    directory = os.environ.get("BALD_LEAN_BIN")
    if directory:
        return [Path(directory) / name]
    return ["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name(name + ".lean")]
