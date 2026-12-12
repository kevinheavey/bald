"""Command-line and filesystem setup for linker verification scripts."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import shutil
import tempfile


@contextmanager
def linker_survey(description, help_text=None):
    """Run a survey of a supplied linker in a fresh scratch directory."""
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--linker", type=Path, required=True, help=help_text)
    linker = parser.parse_args().linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        yield linker, Path(directory)


def linker_alias(linker, alias):
    """Select the driver through argv[0] without requiring Windows symlink privileges."""
    if os.name == "nt":
        shutil.copy2(linker, alias)
    else:
        alias.symlink_to(linker)
